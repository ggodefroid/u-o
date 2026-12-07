#!/usr/bin/env python3
"""aiio bridge: links Claude Code on this PC with the aiio companion (USB).

    python tools/claude_bridge.py                run (finds the device by itself)
    python tools/claude_bridge.py --port COM6    run on a given port
    python tools/claude_bridge.py install        hooks + status line in ~/.claude/settings.json
    python tools/claude_bridge.py install --autostart   ... and start the bridge at login
    python tools/claude_bridge.py uninstall      remove all of it
    python tools/claude_bridge.py demo           fake Claude activity, to watch Claw'd
    python tools/claude_bridge.py state          what the running bridge sees
    python tools/claude_bridge.py shot out.png [scale]   device screenshot through the bridge
    python tools/claude_bridge.py pause [seconds]        free the USB port (to flash the device)

What it does
  * Claude Code hooks (tools/claude_hook.py) report every session event here on
    127.0.0.1; the bridge merges all sessions into one state for Claw'd:
    think / search / code / wait / done / idle.
  * Usage gauges: the Claude Code status line (tools/claude_statusline.py) gives
    the 5-hour and weekly usage locally. Only when no local data is available,
    the bridge asks the account (the OAuth token Claude Code saved in
    ~/.claude/.credentials.json, sent only to api.anthropic.com).
  * Device buttons: launch Claude Code in a new terminal, hold Space for voice
    dictation (/voice), emergency stop (Esc to the Claude windows + every
    session's next hook is denied for a few seconds).
  * Board microphone: while its mic button is on, the board streams its microphone;
    it is played into a virtual audio cable (Steam Streaming Microphone, or
    AIIO_MIC_DEVICE). Meanwhile the cable is made the Windows default recording
    device (Claude Code's dictation records that one), then the previous default
    is put back.
Standard library only: no pip install needed.
"""
import argparse
import array
import base64
import datetime
import glob
import json
import os
import queue
import re
import shutil
import socket
import struct
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

VERSION = "1.0"
HTTP_PORT = int(os.environ.get("AIIO_BRIDGE_PORT", "47777"))
IS_WIN = os.name == "nt"
IS_MAC = sys.platform == "darwin"
HERE = os.path.dirname(os.path.abspath(__file__))
CLAUDE_DIR = os.environ.get("CLAUDE_CONFIG_DIR") or os.path.join(os.path.expanduser("~"), ".claude")
LAUNCH_TITLE = "Claude Code (aiio)"
HALT_SECONDS = 20
ESPRESSIF_VID = "303A"
PRIO = {"wait": 5, "code": 4, "search": 3, "think": 2, "done": 1, "idle": 0}

_log_file = None


def log(*a):
    line = time.strftime("%H:%M:%S ") + " ".join(str(x) for x in a)
    if sys.stdout:
        try:
            print(line, flush=True)
            return
        except Exception:
            pass
    global _log_file
    if _log_file is None:
        _log_file = open(os.path.join(CLAUDE_DIR, "aiio_bridge.log"), "a", encoding="utf-8")
    _log_file.write(line + "\n")
    _log_file.flush()


# ====================================================================== serial
if IS_WIN:
    import ctypes
    from ctypes import wintypes

    _k32 = ctypes.WinDLL("kernel32", use_last_error=True)

    class _DCB(ctypes.Structure):
        _fields_ = [("DCBlength", wintypes.DWORD), ("BaudRate", wintypes.DWORD), ("fBits", wintypes.DWORD),
                    ("wReserved", wintypes.WORD), ("XonLim", wintypes.WORD), ("XoffLim", wintypes.WORD),
                    ("ByteSize", wintypes.BYTE), ("Parity", wintypes.BYTE), ("StopBits", wintypes.BYTE),
                    ("XonChar", ctypes.c_char), ("XoffChar", ctypes.c_char), ("ErrorChar", ctypes.c_char),
                    ("EofChar", ctypes.c_char), ("EvtChar", ctypes.c_char), ("wReserved1", wintypes.WORD)]

    class _TIMEOUTS(ctypes.Structure):
        _fields_ = [("ReadIntervalTimeout", wintypes.DWORD), ("ReadTotalTimeoutMultiplier", wintypes.DWORD),
                    ("ReadTotalTimeoutConstant", wintypes.DWORD), ("WriteTotalTimeoutMultiplier", wintypes.DWORD),
                    ("WriteTotalTimeoutConstant", wintypes.DWORD)]

    _k32.CreateFileW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD, wintypes.LPVOID,
                                 wintypes.DWORD, wintypes.DWORD, wintypes.HANDLE]
    _k32.CreateFileW.restype = wintypes.HANDLE
    _k32.ReadFile.argtypes = [wintypes.HANDLE, wintypes.LPVOID, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD),
                              wintypes.LPVOID]
    _k32.WriteFile.argtypes = [wintypes.HANDLE, wintypes.LPCVOID, wintypes.DWORD, ctypes.POINTER(wintypes.DWORD),
                               wintypes.LPVOID]
    _k32.GetCommState.argtypes = [wintypes.HANDLE, ctypes.POINTER(_DCB)]
    _k32.SetCommState.argtypes = [wintypes.HANDLE, ctypes.POINTER(_DCB)]
    _k32.SetCommTimeouts.argtypes = [wintypes.HANDLE, ctypes.POINTER(_TIMEOUTS)]
    _k32.SetupComm.argtypes = [wintypes.HANDLE, wintypes.DWORD, wintypes.DWORD]
    _k32.CloseHandle.argtypes = [wintypes.HANDLE]
    _INVALID = wintypes.HANDLE(-1).value

    class SerialPort:
        """Bare Win32 serial port. DTR / RTS stay low: toggling them resets the ESP32."""

        def __init__(self, name):
            self.h = _k32.CreateFileW("\\\\.\\" + name, 0xC0000000, 0, None, 3, 0, None)
            if self.h in (None, _INVALID):
                raise OSError(ctypes.get_last_error(), f"cannot open {name}")
            _k32.SetupComm(self.h, 65536, 65536)
            dcb = _DCB()
            dcb.DCBlength = ctypes.sizeof(_DCB)
            _k32.GetCommState(self.h, ctypes.byref(dcb))
            dcb.BaudRate = 115200
            dcb.fBits = 1          # fBinary, DTR_CONTROL_DISABLE, RTS_CONTROL_DISABLE, no flow control
            dcb.ByteSize, dcb.Parity, dcb.StopBits = 8, 0, 0
            if not _k32.SetCommState(self.h, ctypes.byref(dcb)):
                err = ctypes.get_last_error()
                self.close()
                raise OSError(err, "SetCommState failed")
            # return at once with what is there, or after 40 ms
            _k32.SetCommTimeouts(self.h, ctypes.byref(_TIMEOUTS(0xFFFFFFFF, 0xFFFFFFFF, 40, 0, 1000)))
            self.buf = ctypes.create_string_buffer(65536)

        def read(self):
            n = wintypes.DWORD(0)
            if not _k32.ReadFile(self.h, self.buf, 65536, ctypes.byref(n), None):
                raise OSError(ctypes.get_last_error(), "read failed")
            return self.buf.raw[:n.value]

        def write(self, data):
            n = wintypes.DWORD(0)
            if not _k32.WriteFile(self.h, data, len(data), ctypes.byref(n), None):
                raise OSError(ctypes.get_last_error(), "write failed")

        def close(self):
            if self.h not in (None, _INVALID):
                _k32.CloseHandle(self.h)
            self.h = None
else:
    import fcntl
    import select
    import termios
    import tty

    class SerialPort:
        def __init__(self, name):
            self.fd = os.open(name, os.O_RDWR | os.O_NOCTTY | os.O_NONBLOCK)
            tty.setraw(self.fd)
            attr = termios.tcgetattr(self.fd)
            attr[2] &= ~termios.HUPCL
            termios.tcsetattr(self.fd, termios.TCSANOW, attr)
            # RTS low first, then DTR (DTR low while RTS high would reset the chip)
            for bit in (termios.TIOCM_RTS, termios.TIOCM_DTR):
                try:
                    fcntl.ioctl(self.fd, termios.TIOCMBIC, struct.pack("I", bit))
                except OSError:
                    pass

        def read(self):
            r, _, _ = select.select([self.fd], [], [], 0.04)
            if not r:
                return b""
            data = os.read(self.fd, 65536)
            if not data:
                raise OSError("device gone")
            return data

        def write(self, data):
            while data:
                try:
                    n = os.write(self.fd, data)
                    data = data[n:]
                except BlockingIOError:
                    select.select([], [self.fd], [], 0.5)

        def close(self):
            try:
                os.close(self.fd)
            except OSError:
                pass


def find_port():
    """The aiio board enumerates as Espressif USB-Serial-JTAG (VID 303A)."""
    if IS_WIN:
        import winreg
        active = set()
        try:
            k = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"HARDWARE\DEVICEMAP\SERIALCOMM")
            for i in range(256):
                try:
                    active.add(winreg.EnumValue(k, i)[1])
                except OSError:
                    break
        except OSError:
            pass
        try:
            usb = winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SYSTEM\CurrentControlSet\Enum\USB")
        except OSError:
            return None
        for i in range(4096):
            try:
                dev = winreg.EnumKey(usb, i)
            except OSError:
                break
            if not dev.upper().startswith("VID_" + ESPRESSIF_VID):
                continue
            dk = winreg.OpenKey(usb, dev)
            for j in range(64):
                try:
                    inst = winreg.EnumKey(dk, j)
                except OSError:
                    break
                try:
                    pk = winreg.OpenKey(dk, inst + r"\Device Parameters")
                    name = winreg.QueryValueEx(pk, "PortName")[0]
                except OSError:
                    continue
                if name in active:
                    return name
        return None
    if IS_MAC:
        c = sorted(glob.glob("/dev/cu.usbmodem*"))
        return c[0] if c else None
    for tty_dir in sorted(glob.glob("/sys/class/tty/ttyACM*")):
        try:
            vid = open(os.path.join(tty_dir, "device", "..", "idVendor")).read().strip()
        except OSError:
            continue
        if vid.upper() == ESPRESSIF_VID:
            return "/dev/" + os.path.basename(tty_dir)
    return None


# ====================================================================== desktop control
class Desktop:
    """Windows of Claude Code, focus and synthetic keys (Esc, held Space)."""

    SPINNER = "✳✻✽✶✢·*"
    TERMINALS = {"windowsterminal.exe", "openconsole.exe", "conhost.exe", "mintty.exe", "alacritty.exe",
                 "wezterm-gui.exe", "cmd.exe", "powershell.exe", "pwsh.exe", "tabby.exe", "hyper.exe"}

    def __init__(self, dry=False):
        self.dry = dry
        self.hold_stop = None
        self.hold_thread = None
        if IS_WIN:
            self._init_win()

    # ------------------------------------------------------------- windows
    def _init_win(self):
        u = ctypes.WinDLL("user32", use_last_error=True)
        self.u = u
        W = wintypes
        self.EnumProc = ctypes.WINFUNCTYPE(W.BOOL, W.HWND, W.LPARAM)
        u.EnumWindows.argtypes = [self.EnumProc, W.LPARAM]
        u.GetWindowTextW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u.GetWindowTextLengthW.argtypes = [W.HWND]
        u.GetClassNameW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u.IsWindowVisible.argtypes = [W.HWND]
        u.IsIconic.argtypes = [W.HWND]
        u.GetWindowThreadProcessId.argtypes = [W.HWND, ctypes.POINTER(W.DWORD)]
        u.GetWindowThreadProcessId.restype = W.DWORD
        u.SetForegroundWindow.argtypes = [W.HWND]
        u.BringWindowToTop.argtypes = [W.HWND]
        u.ShowWindow.argtypes = [W.HWND, ctypes.c_int]
        u.GetForegroundWindow.restype = W.HWND
        u.AttachThreadInput.argtypes = [W.DWORD, W.DWORD, W.BOOL]
        u.MapVirtualKeyW.argtypes = [W.UINT, W.UINT]
        u.MapVirtualKeyW.restype = W.UINT
        _k32.OpenProcess.argtypes = [W.DWORD, W.BOOL, W.DWORD]
        _k32.OpenProcess.restype = W.HANDLE
        _k32.QueryFullProcessImageNameW.argtypes = [W.HANDLE, W.DWORD, W.LPWSTR, ctypes.POINTER(W.DWORD)]
        _k32.GetCurrentThreadId.restype = W.DWORD

        class KEYBDINPUT(ctypes.Structure):
            _fields_ = [("wVk", W.WORD), ("wScan", W.WORD), ("dwFlags", W.DWORD), ("time", W.DWORD),
                        ("dwExtraInfo", ctypes.c_size_t)]

        class MOUSEINPUT(ctypes.Structure):
            _fields_ = [("dx", W.LONG), ("dy", W.LONG), ("mouseData", W.DWORD), ("dwFlags", W.DWORD),
                        ("time", W.DWORD), ("dwExtraInfo", ctypes.c_size_t)]

        class _U(ctypes.Union):
            _fields_ = [("mi", MOUSEINPUT), ("ki", KEYBDINPUT)]

        class INPUT(ctypes.Structure):
            _fields_ = [("type", W.DWORD), ("u", _U)]

        self.INPUT, self.KEYBDINPUT = INPUT, KEYBDINPUT
        u.SendInput.argtypes = [W.UINT, ctypes.POINTER(INPUT), ctypes.c_int]

    def _exe(self, hwnd):
        pid = wintypes.DWORD()
        self.u.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
        h = _k32.OpenProcess(0x1000, False, pid.value)
        if not h:
            return ""
        try:
            buf = ctypes.create_unicode_buffer(1024)
            n = wintypes.DWORD(1024)
            return buf.value if _k32.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(n)) else ""
        finally:
            _k32.CloseHandle(h)

    def _windows(self):
        out = []

        def cb(h, _):
            if self.u.IsWindowVisible(h):
                n = self.u.GetWindowTextLengthW(h)
                if n:
                    t = ctypes.create_unicode_buffer(n + 1)
                    self.u.GetWindowTextW(h, t, n + 1)
                    out.append((h, t.value))
            return True

        self.u.EnumWindows(self.EnumProc(cb), 0)
        return out

    def claude_windows(self, cli_only=False):
        """[(priority, hwnd, title)]: the one we launched, terminals running Claude Code,
        then the Claude desktop app."""
        if not IS_WIN:
            return self._x_windows()
        res = []
        for h, title in self._windows():
            exe = self._exe(h).lower()
            name = os.path.basename(exe)
            if title == LAUNCH_TITLE:
                res.append((0, h, title))
            elif name in self.TERMINALS and ("claude" in title.lower() or title[:1] in self.SPINNER):
                res.append((1, h, title))
            elif not cli_only and name == "claude.exe" and "windowsapps" in exe and title.strip() == "Claude":
                res.append((2, h, title))
        return sorted(res, key=lambda r: r[0])

    def is_terminal(self, hwnd):
        return IS_WIN and os.path.basename(self._exe(hwnd).lower()) in self.TERMINALS

    def foreground(self):
        return self.u.GetForegroundWindow() if IS_WIN else None

    def focus(self, hwnd):
        u = self.u
        if u.GetForegroundWindow() == hwnd:
            return True
        if u.IsIconic(hwnd):
            u.ShowWindow(hwnd, 9)   # SW_RESTORE
        fg = u.GetForegroundWindow()
        me = _k32.GetCurrentThreadId()
        other = u.GetWindowThreadProcessId(fg, None) if fg else 0
        if other and other != me:
            u.AttachThreadInput(me, other, True)
        u.BringWindowToTop(hwnd)
        u.SetForegroundWindow(hwnd)
        if other and other != me:
            u.AttachThreadInput(me, other, False)
        time.sleep(0.06)
        if u.GetForegroundWindow() != hwnd:
            self.key(0x12)   # a lone Alt tap unlocks SetForegroundWindow
            self.key(0x12, up=True)
            u.SetForegroundWindow(hwnd)
            time.sleep(0.06)
        return u.GetForegroundWindow() == hwnd

    def key(self, vk, up=False):
        ki = self.KEYBDINPUT(vk, self.u.MapVirtualKeyW(vk, 0), 2 if up else 0, 0, 0)
        inp = self.INPUT(1)
        inp.u.ki = ki
        self.u.SendInput(1, ctypes.byref(inp), ctypes.sizeof(self.INPUT))

    # ------------------------------------------------------------- X11 (xdotool)
    def _x_windows(self):
        if IS_MAC or not shutil.which("xdotool"):
            return []
        try:
            ids = subprocess.run(["xdotool", "search", "--onlyvisible", "--name", "Claude"], capture_output=True,
                                 text=True, timeout=3).stdout.split()
        except Exception:
            return []
        return [(1, i, "") for i in ids]

    def _x(self, *args):
        subprocess.run(["xdotool", *args], timeout=3, capture_output=True)

    # ------------------------------------------------------------- Wayland (ydotool)
    # Wayland lets no client find or focus other windows, so keys go to the focused one.
    # ydotool needs its daemon (ydotoold) running with a socket the user can reach.
    def _ydo(self):
        return not IS_WIN and not IS_MAC and bool(os.environ.get("WAYLAND_DISPLAY")) and bool(shutil.which("ydotool"))

    def _y(self, *args):
        subprocess.run(["ydotool", *args], timeout=3, capture_output=True)

    # ------------------------------------------------------------- actions
    def interrupt_all(self):
        """Esc to every Claude window (interrupts the current turn), then give focus back."""
        wins = self.claude_windows()
        if self.dry:
            log("dry run: would send Esc to", [t for _, _, t in wins])
            return len(wins)
        if IS_WIN:
            back = self.foreground()
            for _, h, _ in wins:
                if self.focus(h):
                    self.key(0x1B)
                    self.key(0x1B, up=True)
                    time.sleep(0.05)
            if back and wins:
                self.focus(back)
        elif wins:
            for _, w, _ in wins:
                self._x("windowactivate", "--sync", str(w))
                self._x("key", "Escape")
        return len(wins)

    def hold_space(self, on):
        """Push-to-talk for Claude Code voice dictation: Space held (auto-repeat) while on."""
        if not on:
            if self.hold_stop:
                self.hold_stop.set()
            return True
        if self.hold_thread and self.hold_thread.is_alive():
            return True
        if self.dry:
            log("dry run: would hold Space in", [t for _, _, t in self.claude_windows(cli_only=True)])
            return True
        target = None
        if IS_WIN:
            fg = self.foreground()
            wins = self.claude_windows(cli_only=True)
            if fg and (self.is_terminal(fg) or any(h == fg for _, h, _ in wins)):
                target = fg
            elif wins:
                target = wins[0][1]
            if not target or not self.focus(target):
                return False
        elif self._ydo():
            target = None    # the focused window
        else:
            wins = self.claude_windows()
            if not wins:
                return False
            self._x("windowactivate", "--sync", str(wins[0][1]))
            target = wins[0][1]
        self.hold_stop = threading.Event()
        self.hold_thread = threading.Thread(target=self._hold, args=(target, self.hold_stop), daemon=True)
        self.hold_thread.start()
        return True

    def _hold(self, target, stop):
        t0 = time.time()
        ydo = not IS_WIN and self._ydo()
        if ydo:
            self._y("key", "57:1")    # KEY_SPACE down; the Wayland client repeats a held key itself
        try:
            while not stop.is_set() and time.time() - t0 < 120:
                if IS_WIN:
                    if self.foreground() != target:
                        break        # the user switched windows: let go
                    self.key(0x20)  # repeated key-down = what a held key sends
                elif not ydo:
                    self._x("keydown", "space")
                stop.wait(0.033)
        finally:
            if IS_WIN:
                self.key(0x20, up=True)
            elif ydo:
                self._y("key", "57:0")
            else:
                self._x("keyup", "space")
            stop.set()


# ====================================================================== launching Claude Code
def version_key(path):
    m = re.search(r"claude-code[\\/](\d+(?:\.\d+)*)", path)
    return tuple(int(x) for x in m.group(1).split(".")) if m else (0,)


def find_claude_cli():
    p = shutil.which("claude")
    if p:
        return p
    for c in [os.path.expanduser("~/.local/bin/claude.exe" if IS_WIN else "~/.local/bin/claude"),
              os.path.expanduser("~/.claude/local/claude")]:
        if os.path.exists(c):
            return c
    if IS_WIN:
        # the copy bundled with the Claude desktop app
        base = os.environ.get("LOCALAPPDATA", "")
        cands = glob.glob(os.path.join(base, "Claude-Data", "*", "claude-code", "*", "*", "claude.exe"))
        cands += glob.glob(os.path.join(base, "Claude-Data", "*", "claude-code", "*", "claude.exe"))
        if cands:
            return max(cands, key=version_key)
    return None


def launch_claude(cwd):
    cwd = cwd if cwd and os.path.isdir(cwd) else os.path.expanduser("~")
    exe = find_claude_cli()
    if IS_WIN:
        if not exe:
            app = shutil.which("claude-desktop")
            if app:
                subprocess.Popen([app], cwd=cwd)
                return "Application Claude ouverte"
            return None
        wt = shutil.which("wt")
        if wt:
            subprocess.Popen([wt, "-w", "new", "new-tab", "--title", LAUNCH_TITLE, "--suppressApplicationTitle",
                              "-d", cwd, exe])
        else:
            subprocess.Popen(["cmd", "/c", "start", LAUNCH_TITLE, "/D", cwd, exe])
        return "Claude Code lancé"
    exe = exe or "claude"
    if IS_MAC:
        script = f'tell application "Terminal" to do script "cd {json.dumps(cwd)[1:-1]} && {exe}"'
        subprocess.Popen(["osascript", "-e", script, "-e", 'tell application "Terminal" to activate'])
        return "Claude Code lancé"
    terms = [(os.environ.get("TERMINAL"), ["-e"]), ("x-terminal-emulator", ["-e"]), ("gnome-terminal", ["--"]),
             ("konsole", ["-e"]), ("xfce4-terminal", ["-x"]), ("kitty", []), ("alacritty", ["-e"]),
             ("wezterm", ["start", "--"]), ("foot", []), ("xterm", ["-e"])]
    for term, pre in terms:
        if term and shutil.which(term):
            subprocess.Popen([term, *pre, exe], cwd=cwd, start_new_session=True)
            return "Claude Code lancé"
    return None


# ====================================================================== usage (account fallback)
def iso_epoch(v):
    if v is None:
        return None
    if isinstance(v, (int, float)):
        return float(v)
    try:
        return datetime.datetime.fromisoformat(str(v).replace("Z", "+00:00")).timestamp()
    except ValueError:
        return None


def account_usage():
    """Usage from the account, with the token Claude Code saved (never refreshed or stored by us)."""
    path = os.path.join(CLAUDE_DIR, ".credentials.json")
    try:
        oauth = json.load(open(path, encoding="utf-8")).get("claudeAiOauth") or {}
    except (OSError, ValueError):
        return None
    tok = oauth.get("accessToken")
    exp = oauth.get("expiresAt")
    if not tok or (exp and exp / 1000 < time.time()):
        return None
    req = urllib.request.Request("https://api.anthropic.com/api/oauth/usage", headers={
        "Authorization": "Bearer " + tok, "anthropic-beta": "oauth-2025-04-20",
        "Accept": "application/json", "User-Agent": "aiio-bridge/" + VERSION})
    with urllib.request.urlopen(req, timeout=10) as r:
        d = json.load(r)

    def win(k):
        w = d.get(k) or {}
        u = w.get("utilization", w.get("used_percentage"))
        return (float(u) if u is not None else None), iso_epoch(w.get("resets_at"))

    p5, r5 = win("five_hour")
    p7, r7 = win("seven_day")
    if p5 is None and p7 is None:
        return None
    return {"p5": p5, "r5": r5, "p7": p7, "r7": r7, "t": time.time()}


# ====================================================================== text helpers
_OK_CHARS = set(range(0x20, 0x7F)) | set(range(0xA0, 0x100)) | {0x2013, 0x2014, 0x2019, 0x201C, 0x201D, 0x2022,
                                                                  0x2026, 0x20AC}


def clean(text, max_bytes=88):
    """Only characters the device fonts have, on one line, at most max_bytes of UTF-8."""
    s = "".join(c if ord(c) in _OK_CHARS else ("'" if c in "‘`" else "?") for c in " ".join(str(text).split()))
    while len(s.encode()) > max_bytes:
        s = s[:-2] + "…"
    return s


def base(p):
    return re.split(r"[\\/]", str(p).rstrip("/\\"))[-1] if p else ""


def domain(url):
    try:
        return urllib.parse.urlparse(url).netloc.removeprefix("www.") or url
    except Exception:
        return url


def tool_activity(ev):
    t = ev.get("tool", "")
    tl = t.lower()
    f = base(ev.get("file_path") or ev.get("notebook_path") or "")
    if t == "WebSearch":
        return "search", f"Cherche « {ev.get('query', '')} »"
    if t == "WebFetch":
        return "search", "Lit " + domain(ev.get("url", ""))
    if t in ("Edit", "MultiEdit", "NotebookEdit"):
        return "code", ("Édite " + f) if f else "Édite du code"
    if t == "Write":
        return "code", ("Écrit " + f) if f else "Écrit un fichier"
    if t in ("Bash", "PowerShell"):
        cmd = (ev.get("command") or "").split("\n")[0]
        return "code", "$ " + cmd if cmd else "Lance une commande"
    if t == "Read":
        return "think", ("Lit " + f) if f else "Lit un fichier"
    if t in ("Grep", "Glob", "LS"):
        pat = ev.get("pattern")
        return "think", f"Fouille « {pat} »" if pat else "Fouille le code"
    if t in ("Task", "Agent"):
        return "think", "Délègue à un agent"
    if t == "Workflow":
        return "think", "Lance une équipe d'agents"
    if t == "TodoWrite" or "plan" in tl:
        return "think", "Fait sa liste"
    if tl.startswith("mcp__"):
        short = t.split("__")[-1]
        if any(k in tl for k in ("search", "fetch", "brows", "navigat", "web", "page", "find")):
            return "search", f"Cherche ({short})"
        return "think", "Utilise " + short
    return "think", "Utilise " + t


EFFORTS = {"low": 1, "medium": 2, "high": 3, "xhigh": 4, "max": 5}


def tool_subject(ev):
    """What the current tool works on, for the device's lines: (kind, value)."""
    t = ev.get("tool", "")
    f = base(ev.get("file_path") or ev.get("notebook_path") or "")
    if f and t in ("Read", "Edit", "MultiEdit", "Write", "NotebookEdit"):
        return "f", f
    if t in ("Grep", "Glob") and ev.get("pattern"):
        return "p", ev["pattern"]
    if t == "WebSearch" and ev.get("query"):
        return "q", ev["query"]
    if t == "WebFetch" and ev.get("url"):
        return "q", domain(ev["url"])
    if t in ("Bash", "PowerShell") and ev.get("command"):
        return "c", ev["command"].split("\n")[0]
    return "-", ""


def model_name(mid):
    """claude-opus-5-5 -> Opus 5.5, claude-3-5-sonnet-20241022 -> Sonnet 3.5."""
    if not mid:
        return ""
    m = str(mid).lower().split("[")[0]
    fam = re.search(r"(opus|sonnet|haiku|fable|mythos)", m)
    if not fam:
        return clean(m.removeprefix("claude-"), 22)
    nums = [n for n in re.findall(r"\d+", m) if len(n) < 4]     # leave the dates out
    ver = ".".join(nums[:2])
    return fam.group(1).capitalize() + (" " + ver if ver else "")


def effort_level(v):
    if isinstance(v, dict):
        v = v.get("level") or v.get("effort") or next((x for x in v.values() if isinstance(x, str)), None)
    return EFFORTS.get(str(v).lower(), 0) if v else 0


_tcache = {}


def transcript_info(path):
    """(model id, effort, speed) of the last main-thread answer of a session transcript."""
    try:
        st = os.stat(path)
    except (OSError, TypeError, ValueError):
        return None
    key = (st.st_size, st.st_mtime_ns)
    c = _tcache.get(path)
    if c and c[0] == key:
        return c[1]
    res = None
    try:
        with open(path, "rb") as f:
            f.seek(max(0, st.st_size - 512 * 1024))
            data = f.read()
    except OSError:
        return None
    for line in reversed(data.split(b"\n")):
        if b'"assistant"' not in line:
            continue
        try:
            d = json.loads(line)
        except ValueError:
            continue
        if d.get("type") != "assistant" or d.get("isSidechain"):
            continue
        msg = d.get("message") or {}
        mid = msg.get("model")
        if not mid or str(mid).startswith("<"):
            continue
        res = (mid, d.get("effort") or d.get("perTurnEffort"), (msg.get("usage") or {}).get("speed"))
        break
    if len(_tcache) > 64:
        _tcache.clear()
    _tcache[path] = (key, res)
    return res


def latest_transcript():
    """Newest session transcript of the last day: shows a model before any hook."""
    best = None
    for p in glob.glob(os.path.join(CLAUDE_DIR, "projects", "*", "*.jsonl")):
        try:
            m = os.path.getmtime(p)
        except OSError:
            continue
        if time.time() - m < 86400 and (best is None or m > best[0]):
            best = (m, p)
    return best[1] if best else None


# ====================================================================== device link
# ====================================================================== board microphone -> PC
MIC_DEVICE = os.environ.get("AIIO_MIC_DEVICE", "Steam Streaming Mic")
MIC_GAIN = float(os.environ.get("AIIO_MIC_GAIN", "0.045"))   # the Steam cable amplifies ~22x
MIC_PREROLL = 0.35     # s of silence first: Claude Code starts recording a moment after Space

if IS_WIN:
    class _WFMT(ctypes.Structure):
        _fields_ = [("wFormatTag", wintypes.WORD), ("nChannels", wintypes.WORD), ("nSamplesPerSec", wintypes.DWORD),
                    ("nAvgBytesPerSec", wintypes.DWORD), ("nBlockAlign", wintypes.WORD),
                    ("wBitsPerSample", wintypes.WORD), ("cbSize", wintypes.WORD)]

    class _WHDR(ctypes.Structure):
        _fields_ = [("lpData", ctypes.c_void_p), ("dwBufferLength", wintypes.DWORD),
                    ("dwBytesRecorded", wintypes.DWORD), ("dwUser", ctypes.c_void_p), ("dwFlags", wintypes.DWORD),
                    ("dwLoops", wintypes.DWORD), ("lpNext", ctypes.c_void_p), ("reserved", ctypes.c_void_p)]

    class _WCAPS(ctypes.Structure):
        _fields_ = [("wMid", wintypes.WORD), ("wPid", wintypes.WORD), ("vDriverVersion", wintypes.UINT),
                    ("szPname", wintypes.WCHAR * 32), ("dwFormats", wintypes.DWORD), ("wChannels", wintypes.WORD),
                    ("wReserved1", wintypes.WORD), ("dwSupport", wintypes.DWORD)]


class BoardMic:
    """The board's microphone for Claude Code's voice dictation.

    Claude Code records the Windows default input device. While its mic button is on, the board
    streams its microphone as "@A" lines (16 kHz mono 16-bit); they are played here into the
    playback side of a virtual audio cable (Steam Streaming Microphone by default), whose
    recording side must be the Windows default input. Windows only (winmm through ctypes)."""

    RATE = 16000

    def __init__(self):
        self.lock = threading.Lock()
        self.h = None
        self.busy = []           # (header, buffer) queued in winmm
        self.end = 0.0           # when the last queued sample will have played
        self.last = 0.0          # last block from the board
        self.name = None
        self.missing_logged = False
        self.secs = 0.0
        self.peak = 0
        self.mm = None
        if IS_WIN:
            mm = ctypes.WinDLL("winmm")
            hdr = [ctypes.c_void_p, ctypes.POINTER(_WHDR), wintypes.UINT]
            mm.waveOutOpen.argtypes = [ctypes.POINTER(ctypes.c_void_p), wintypes.UINT, ctypes.POINTER(_WFMT),
                                       ctypes.c_void_p, ctypes.c_void_p, wintypes.DWORD]
            mm.waveOutPrepareHeader.argtypes = mm.waveOutWrite.argtypes = mm.waveOutUnprepareHeader.argtypes = hdr
            mm.waveOutReset.argtypes = mm.waveOutClose.argtypes = [ctypes.c_void_p]
            mm.waveOutGetDevCapsW.argtypes = mm.waveInGetDevCapsW.argtypes = [ctypes.c_size_t, ctypes.POINTER(_WCAPS),
                                                                              wintypes.UINT]
            mm.waveInMessage.argtypes = [ctypes.c_void_p, wintypes.UINT, ctypes.c_void_p, ctypes.c_void_p]
            self.mm = mm

    # ------------------------------------------------------------- devices
    def _find_out(self):
        for i in range(self.mm.waveOutGetNumDevs()):
            c = _WCAPS()
            if not self.mm.waveOutGetDevCapsW(i, ctypes.byref(c), ctypes.sizeof(c)) and \
                    MIC_DEVICE.lower() in c.szPname.lower():
                return i, c.szPname
        return None, None

    def default_input(self):
        """Name of the Windows default recording device (as winmm sees it), or None."""
        if not self.mm:
            return None
        dev, flags = wintypes.DWORD(), wintypes.DWORD()
        if self.mm.waveInMessage(ctypes.c_void_p(0xFFFFFFFF), 0x2015,          # DRVM_MAPPER_PREFERRED_GET
                                 ctypes.byref(dev), ctypes.byref(flags)):
            return None
        c = _WCAPS()
        if self.mm.waveInGetDevCapsW(dev.value, ctypes.byref(c), ctypes.sizeof(c)):
            return None
        return c.szPname

    def available(self):
        return bool(self.mm) and self._find_out()[0] is not None

    def routed(self):
        """True when Claude Code would hear the cable: its microphone is the default input."""
        name = self.default_input()
        return name is not None and MIC_DEVICE.lower() in name.lower()

    def _open(self):
        i, name = self._find_out()
        if i is None:
            if not self.missing_logged:
                log(f"board mic: no playback device like {MIC_DEVICE!r} (Steam, or set AIIO_MIC_DEVICE): "
                    "Claude Code keeps the PC microphone")
                self.missing_logged = True
            return False
        h = ctypes.c_void_p()
        fmt = _WFMT(1, 1, self.RATE, self.RATE * 2, 2, 16, 0)
        r = self.mm.waveOutOpen(ctypes.byref(h), i, ctypes.byref(fmt), None, None, 0)
        if r:
            if not self.missing_logged:
                log(f"board mic: cannot open {name} (error {r})")
                self.missing_logged = True
            return False
        self.h, self.missing_logged = h, False
        if name != self.name:
            log(f"board mic: playing into {name}")
            self.name = name
        return True

    # ------------------------------------------------------------- sound
    def _write(self, pcm):
        buf = ctypes.create_string_buffer(pcm, len(pcm))
        hdr = _WHDR(ctypes.cast(buf, ctypes.c_void_p), len(pcm), 0, None, 0, 0, None, None)
        self.mm.waveOutPrepareHeader(self.h, ctypes.byref(hdr), ctypes.sizeof(hdr))
        self.mm.waveOutWrite(self.h, ctypes.byref(hdr), ctypes.sizeof(hdr))
        self.busy.append((hdr, buf))
        self.end = max(self.end, time.time()) + len(pcm) / (2 * self.RATE)

    def _reclaim(self, all_=False):
        keep = []
        for hdr, buf in self.busy:
            if all_ or hdr.dwFlags & 1:          # WHDR_DONE
                self.mm.waveOutUnprepareHeader(self.h, ctypes.byref(hdr), ctypes.sizeof(hdr))
            else:
                keep.append((hdr, buf))
        self.busy = keep

    def feed(self, b64):
        """One "@A" line from the board (Device thread)."""
        if not self.mm:
            return
        try:
            raw = base64.b64decode(b64, validate=True)
        except ValueError:
            return                               # a line broken by a device log line
        a = array.array("h", raw[: len(raw) // 2 * 2])
        if sys.byteorder != "little":
            a.byteswap()
        peak = max(map(abs, a), default=0)
        a = array.array("h", [max(-32768, min(32767, int(x * MIC_GAIN))) for x in a])
        with self.lock:
            now = time.time()
            if self.h is None and not self._open():
                return
            self._reclaim()
            if now - self.last > 0.5:            # a new stream
                self.secs, self.peak = 0.0, 0
                self._write(bytes(int(self.RATE * MIC_PREROLL) * 2))
            self._write(a.tobytes())
            self.last = now
            self.secs += len(a) / self.RATE
            self.peak = max(self.peak, peak)

    def drain_time(self):
        """How long Space must stay held after the board's mic went off: its last words still play."""
        with self.lock:
            now = time.time()
            if now - self.last > 1.0:
                return 0.0
            return min(2.0, max(0.0, self.end - now) + 0.3)

    def idle(self):
        """Close the device a few seconds after the stream ended (Hub.tick)."""
        with self.lock:
            if self.h is None or time.time() - self.last < 3:
                return
            self.mm.waveOutReset(self.h)
            self._reclaim(all_=True)
            self.mm.waveOutClose(self.h)
            self.h = None
            log(f"board mic: {self.secs:.1f} s of sound played (peak {self.peak} of 32767 from the board)")


# ---------------------------------------------------------------------- default recording device
if IS_WIN:
    import uuid

    class _GUID(ctypes.Structure):
        _fields_ = [("Data1", wintypes.DWORD), ("Data2", wintypes.WORD), ("Data3", wintypes.WORD),
                    ("Data4", ctypes.c_ubyte * 8)]

    class _PROPKEY(ctypes.Structure):
        _fields_ = [("fmtid", _GUID), ("pid", wintypes.DWORD)]

    class _PROPVARIANT(ctypes.Structure):
        _fields_ = [("vt", ctypes.c_ushort), ("r1", ctypes.c_ushort), ("r2", ctypes.c_ushort), ("r3", ctypes.c_ushort),
                    ("ptr", ctypes.c_void_p), ("pad", ctypes.c_void_p)]

    _ole = ctypes.WinDLL("ole32")
    _ole.CoInitializeEx.argtypes = [ctypes.c_void_p, wintypes.DWORD]
    _ole.CoInitializeEx.restype = ctypes.c_long
    _ole.CoCreateInstance.argtypes = [ctypes.POINTER(_GUID), ctypes.c_void_p, wintypes.DWORD, ctypes.POINTER(_GUID),
                                      ctypes.POINTER(ctypes.c_void_p)]
    _ole.CoCreateInstance.restype = ctypes.HRESULT
    _ole.CoTaskMemFree.argtypes = [ctypes.c_void_p]
    _ole.PropVariantClear.argtypes = [ctypes.POINTER(_PROPVARIANT)]

    def _guid(s):
        return _GUID.from_buffer_copy(uuid.UUID(s).bytes_le)

    def _vt(obj, idx, *argtypes):
        """method idx of a COM object's vtable"""
        fn = ctypes.cast(obj, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p))).contents[idx]
        return ctypes.WINFUNCTYPE(ctypes.HRESULT, ctypes.c_void_p, *argtypes)(fn)

    def _release(obj):
        if obj and obj.value:
            fn = ctypes.cast(obj, ctypes.POINTER(ctypes.POINTER(ctypes.c_void_p))).contents[2]
            ctypes.WINFUNCTYPE(wintypes.ULONG, ctypes.c_void_p)(fn)(obj)

    def _create(clsid, iid):
        p = ctypes.c_void_p()
        _ole.CoCreateInstance(ctypes.byref(_guid(clsid)), None, 1, ctypes.byref(_guid(iid)), ctypes.byref(p))
        return p


class DefaultMic:
    """The Windows default recording device (console and multimedia roles), switched to the
    virtual cable while the board's mic is on, then put back: Claude Code records the default
    device. Uses IPolicyConfig (undocumented, the interface Windows' own Sound settings use, stable
    since Windows 7). The device it replaced is saved in a file, so a crash cannot leave the
    cable as the default: the next start puts it back."""

    ROLES = (0, 1)      # eConsole, eMultimedia (the communications role is left alone)
    _ENUM = ("BCDE0395-E52F-467C-8E3D-C4579291692E", "A95664D2-9614-4F35-A746-DE8DB63617E6")
    _POLICY = ("870AF99C-171D-4F9E-AF0D-E63DF40C2BC9", "F8679F50-850A-41CF-9C72-430F290290C8")
    _NAME = ("A45C254E-DF1C-4EFD-8020-67D146A850E0", 14)    # PKEY_Device_FriendlyName

    def __init__(self, dry=False):
        self.dry = dry
        self.lock = threading.Lock()
        self.path = os.path.join(CLAUDE_DIR, "aiio_mic_restore.json")

    class _Com:
        def __enter__(self):
            self.hr = _ole.CoInitializeEx(None, 0)          # COINIT_MULTITHREADED
            self.en = _create(*DefaultMic._ENUM)
            return self.en

        def __exit__(self, *a):
            _release(self.en)
            if self.hr in (0, 1):
                _ole.CoUninitialize()

    @staticmethod
    def _id(dev):
        p = ctypes.c_void_p()
        _vt(dev, 5, ctypes.POINTER(ctypes.c_void_p))(dev, ctypes.byref(p))        # IMMDevice::GetId
        s = ctypes.wstring_at(p.value)
        _ole.CoTaskMemFree(p)
        return s

    def _default(self, en, role):
        dev = ctypes.c_void_p()
        try:
            _vt(en, 4, wintypes.UINT, wintypes.UINT, ctypes.POINTER(ctypes.c_void_p))(en, 1, role, ctypes.byref(dev))
            return self._id(dev)
        except OSError:
            return None                    # no recording device at all
        finally:
            _release(dev)

    def _devices(self, en):
        """[(id, friendly name)] of the active recording devices"""
        out = []
        col = ctypes.c_void_p()
        _vt(en, 3, wintypes.UINT, wintypes.DWORD, ctypes.POINTER(ctypes.c_void_p))(en, 1, 1, ctypes.byref(col))
        try:
            n = wintypes.UINT()
            _vt(col, 3, ctypes.POINTER(wintypes.UINT))(col, ctypes.byref(n))
            for i in range(n.value):
                dev, store = ctypes.c_void_p(), ctypes.c_void_p()
                try:
                    _vt(col, 4, wintypes.UINT, ctypes.POINTER(ctypes.c_void_p))(col, i, ctypes.byref(dev))
                    _vt(dev, 4, wintypes.DWORD, ctypes.POINTER(ctypes.c_void_p))(dev, 0, ctypes.byref(store))
                    key, pv = _PROPKEY(_guid(self._NAME[0]), self._NAME[1]), _PROPVARIANT()
                    _vt(store, 5, ctypes.POINTER(_PROPKEY), ctypes.POINTER(_PROPVARIANT))(store, ctypes.byref(key),
                                                                                          ctypes.byref(pv))
                    name = ctypes.wstring_at(pv.ptr) if pv.vt == 31 and pv.ptr else ""   # VT_LPWSTR
                    _ole.PropVariantClear(ctypes.byref(pv))
                    out.append((self._id(dev), name))
                finally:
                    _release(store)
                    _release(dev)
        finally:
            _release(col)
        return out

    def _set(self, dev_id):
        pol = _create(*self._POLICY)
        try:
            for role in self.ROLES:
                _vt(pol, 13, wintypes.LPCWSTR, wintypes.UINT)(pol, dev_id, role)    # SetDefaultEndpoint
        finally:
            _release(pol)

    def to_cable(self):
        """Make the cable the default recording device; True when it is (now or already)."""
        if not IS_WIN:
            return False
        with self.lock:
            try:
                with self._Com() as en:
                    cable = next((i for i, n in self._devices(en) if MIC_DEVICE.lower() in n.lower()), None)
                    if not cable:
                        return False
                    prev = {str(r): self._default(en, r) for r in self.ROLES}
                    if all(v == cable for v in prev.values()):
                        return True
                    if self.dry:
                        log("dry run: would make the cable the default recording device")
                        return True
                    if not os.path.exists(self.path):          # keep the oldest: the user's own device
                        names = dict(self._devices(en))
                        with open(self.path, "w", encoding="utf-8") as f:
                            json.dump({"prev": prev, "names": {k: names.get(v, "?") for k, v in prev.items()}}, f)
                    self._set(cable)
                    return True
            except OSError as e:
                log("default microphone: switch failed:", e)
                return False

    def restore(self):
        """Put back the recording device the cable replaced (no-op when nothing was switched)."""
        if not IS_WIN:
            return
        with self.lock:
            if not os.path.exists(self.path):
                return
            try:
                saved = json.load(open(self.path, encoding="utf-8"))
                pol = None
                with self._Com():
                    pol = _create(*self._POLICY)
                    try:
                        for role, dev_id in (saved.get("prev") or {}).items():
                            if dev_id:
                                _vt(pol, 13, wintypes.LPCWSTR, wintypes.UINT)(pol, dev_id, int(role))
                    finally:
                        _release(pol)
                os.remove(self.path)
            except (OSError, ValueError) as e:
                log("default microphone: restore failed:", e)

    def current(self):
        """Friendly name of the default recording device (console role), for `state`."""
        if not IS_WIN:
            return None
        try:
            with self.lock, self._Com() as en:
                d = self._default(en, 0)
                return next((n for i, n in self._devices(en) if i == d), None)
        except OSError:
            return None


class Device(threading.Thread):
    def __init__(self, hub, port):
        super().__init__(daemon=True)
        self.hub = hub
        self.port_arg = port
        self.q = queue.Queue()
        self.connected = False
        self.port_name = None
        self.pause_until = 0
        self.shot = None
        self._warned = None

    def send(self, line):
        if self.connected:
            self.q.put(line)

    def pause(self, seconds):
        self.pause_until = time.time() + seconds

    def run(self):
        while True:
            if time.time() < self.pause_until:
                time.sleep(0.5)
                continue
            name = self.port_arg or find_port()
            if not name:
                if self._warned != "none":
                    log("device: waiting for the aiio board on USB...")
                    self._warned = "none"
                time.sleep(2)
                continue
            try:
                sp = SerialPort(name)
            except OSError as e:
                if self._warned != name:
                    log(f"device: {name} busy or unavailable ({e}), retrying")
                    self._warned = name
                time.sleep(2)
                continue
            self._warned = None
            self.port_name = name
            while not self.q.empty():
                self.q.get_nowait()
            self.connected = True
            log(f"device: connected on {name}")
            self.q.put(f"cc hello {VERSION}")
            self.hub.device_connected()
            buf = b""
            try:
                while time.time() >= self.pause_until:
                    data = sp.read()
                    if data:
                        buf += data
                        while b"\n" in buf:
                            line, buf = buf.split(b"\n", 1)
                            self.line(line.strip())
                    while not self.q.empty():
                        sp.write((self.q.get_nowait() + "\n").encode("utf-8"))
            except OSError as e:
                log(f"device: lost ({e})")
            finally:
                sp.close()
                self.connected = False
                if time.time() < self.pause_until:
                    log("device: port released")
            time.sleep(1)

    def line(self, raw):
        if raw.startswith(b"@A "):
            self.hub.board_mic.feed(raw[3:])
        elif raw.startswith(b"@C "):
            self.hub.device_event(raw[3:].decode("utf-8", "replace").strip())
        elif self.shot is not None and raw[:2] in (b"@S", b"@R", b"@E"):
            self._shot_line(raw)

    # ------------------------------------------------------------- screenshots
    def screenshot(self, scale=2):
        if not self.connected:
            return None
        self.shot = {"img": None, "w": 0, "h": 0, "done": threading.Event()}
        self.q.put(f"shot {scale}")
        ok = self.shot["done"].wait(40)
        s, self.shot = self.shot, None
        if not ok or s["img"] is None:
            return None
        w, h, img = s["w"], s["h"], s["img"]
        raw = b"".join(b"\x00" + bytes(img[y * w * 3:(y + 1) * w * 3]) for y in range(h))

        def chunk(t, d):
            c = struct.pack(">I", len(d)) + t + d
            return c + struct.pack(">I", zlib.crc32(t + d) & 0xFFFFFFFF)

        return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)) +
                chunk(b"IDAT", zlib.compress(raw, 6)) + chunk(b"IEND", b""))

    def _shot_line(self, raw):
        s = self.shot
        if raw.startswith(b"@S"):
            _, w, h = raw.split()
            s["w"], s["h"] = int(w), int(h)
            s["img"] = bytearray(s["w"] * s["h"] * 3)
        elif raw.startswith(b"@R") and s["img"] is not None:
            try:
                _, y, x, data = raw.split(b" ", 3)
                y, x = int(y), int(x)
                px = base64.b64decode(data)
            except Exception:
                return
            img, w = s["img"], s["w"]
            for i in range(len(px) // 2):
                c = px[2 * i] | px[2 * i + 1] << 8
                o = (y * w + x + i) * 3
                if o + 2 >= len(img):
                    break
                img[o] = ((c >> 11) & 31) * 255 // 31
                img[o + 1] = ((c >> 5) & 63) * 255 // 63
                img[o + 2] = (c & 31) * 255 // 31
        elif raw.startswith(b"@E"):
            s["done"].set()


# ====================================================================== hub
class Session:
    def __init__(self):
        self.state, self.detail = "idle", ""
        self.t = time.time()
        self.linger_until = 0
        self.after = ("think", "")
        self.last_tool = ""
        self.subj = ("-", "")
        self.model = None          # model id of the last answer
        self.effort = 0
        self.fast = False
        self.ultra = False         # "ultracode" in the last prompt
        self.pinned = None         # model announced by PostModelSwitch, until the transcript catches up
        self.sl_t = 0              # last status line report (its fast mode is the freshest)


class Agent:
    """A sub-agent (Agent tool, workflow): one mini Claw'd on the device."""

    def __init__(self, sid, kind):
        self.sid, self.kind = sid, kind
        self.state, self.detail = "think", "Se met au travail"
        self.t = self.t0 = time.time()
        self.linger_until = 0
        self.slot = None           # 0..5 while it has a mini on the device


SLOTS = 6


class Hub:
    def __init__(self, args):
        self.lock = threading.RLock()
        self.push_lock = threading.Lock()
        self.sessions = {}
        self.last_model = None
        self.agents = {}
        self.focus_sid = None      # session of the last main-thread event (its model is shown)
        self.boot_model = None     # (model, effort, speed) from the newest transcript, until a hook
        self.halt_until = 0
        self.q_local = None
        self.q_account = None
        self.account_fail = 0
        self.account_next = 0
        self.last_cwd = args.cwd
        self.sent_state = self.sent_n = self.sent_q = self.sent_subj = self.sent_m = self.sent_sw = None
        self.sent_m_sid = None
        self.last_full = 0
        self.last_ping = 0
        self.desktop = Desktop(dry=args.dry)
        self.dry = args.dry
        self.dev = Device(self, args.port)
        self.mic_on = False
        self.mic_seq = 0
        self.board_mic = BoardMic()
        self.default_mic = DefaultMic(dry=args.dry)
        self.seen_keys = set()

    # ------------------------------------------------------------- hooks
    def on_hook(self, ev):
        e, sid = ev.get("e", ""), ev.get("sid") or "?"
        keyset = (e, tuple(ev.get("keys") or ()))
        if keyset[1] and keyset not in self.seen_keys:
            self.seen_keys.add(keyset)
            log(f"hook fields {e}: {', '.join(keyset[1])}")
        now = time.time()
        halted = now < self.halt_until
        aid = ev.get("agent_id")
        info = transcript_info(ev.get("transcript_path")) if not aid and ev.get("transcript_path") else None
        with self.lock:
            s = self.sessions.get(sid)
            if s is None:
                s = self.sessions[sid] = Session()
            if ev.get("cwd"):
                self.last_cwd = ev["cwd"]
            if aid:
                self._agent_event(e, ev, aid, sid, now)
            else:
                s.t = now
                if e != "SessionEnd" and self._takes_focus(e, ev):
                    self.focus_sid = sid
                self._session_event(s, e, ev, sid, now, halted)
                if e == "SessionEnd" and self.focus_sid == sid:
                    # /clear: the new session follows at once, keep showing this model until then;
                    # otherwise the next most recently active session, or keep the last model
                    left = [(o.t, k) for k, o in self.sessions.items() if o.model]
                    self.focus_sid = max(left)[1] if left and ev.get("reason") != "clear" else None
                lvl = effort_level(ev.get("effort"))
                if e == "PostModelSwitch" and ev.get("to_model"):
                    s.model = s.pinned = ev["to_model"]
                if e == "SessionStart" and ev.get("model") and not s.model:
                    s.model = ev["model"]
                if info:
                    mid, eff, speed = info
                    if s.pinned and mid == s.pinned:
                        s.pinned = None          # the new model answered
                    if not s.pinned:
                        s.model = mid
                    if now - s.sl_t > 120:
                        s.fast = speed not in (None, "", "standard")
                    lvl = lvl or effort_level(eff)
                if lvl:
                    s.effort = lvl
        if (not aid and e != "PostToolUse") or e in ("SubagentStart", "SubagentStop"):
            log(f"hook: {e} {ev.get('tool', '')} [{sid[:8]}{' agent ' + aid[:6] if aid else ''}]")
        self.push()
        if halted and e in ("PreToolUse", "PostToolUse", "PostToolUseFailure", "UserPromptSubmit"):
            left = int(self.halt_until - now) + 1
            return {"halt": True, "reason": f"Arrêt d'urgence demandé depuis le compagnon aiio (encore {left} s)."}
        return {"halt": False}

    def _takes_focus(self, e, ev):
        """The chip shows one session's model: the one the user last spoke to. Tool calls of
        another session only take over when the focused one is quiet (or gone)."""
        if e in ("UserPromptSubmit", "PostModelSwitch") or (e == "SessionStart" and ev.get("source") != "compact"):
            return True
        cur = self.sessions.get(self.focus_sid)
        if cur is None or not cur.model:
            return True
        return e in ("PreToolUse", "PostToolUse", "PostToolUseFailure") and cur.state in ("idle", "done")

    def _session_event(self, s, e, ev, sid, now, halted):
        def set_(st, d=""):
            s.state, s.detail, s.linger_until = st, d, 0

        if e == "SessionStart":
            set_("idle")
        elif e == "SessionEnd":
            self.sessions.pop(sid, None)
            for k in [k for k, a in self.agents.items() if a.sid == sid]:
                del self.agents[k]
        elif e == "UserPromptSubmit":
            set_("think")
            s.subj = ("-", "")
            s.ultra = bool(ev.get("ultra"))
        elif e == "PreToolUse":
            s.last_tool = ev.get("tool", "")
            set_(*tool_activity(ev))
            s.subj = tool_subject(ev)
        elif e in ("PostToolUse", "PostToolUseFailure"):
            linger = {"code": 2.5, "search": 2.0}.get(s.state, 0)
            if linger:
                s.linger_until, s.after = now + linger, ("think", "")
            else:
                set_("think")
        elif e == "Notification":
            nt = ev.get("notification_type", "")
            msg = ev.get("message", "").lower()
            if nt == "permission_prompt" or "permission" in msg:
                set_("wait", f"Autoriser {s.last_tool} ?" if s.last_tool else "Autorisation demandée")
            elif nt != "idle_prompt":
                set_("wait", "Attend ta réponse")
        elif e == "Stop":
            s.subj = ("-", "")
            if halted or now < self.halt_until + 10:
                set_("idle")
            else:
                set_("done")
                s.linger_until, s.after = now + 3.5, ("idle", "")
        elif e == "StopFailure":
            set_("idle")
            self.dev.send("cc msg Claude s'est arrêté sur une erreur")
        elif e == "PreCompact":
            set_("think", "Range ses idées (compactage)")

    def _agent_event(self, e, ev, aid, sid, now):
        if e == "SubagentStop":
            self.agents.pop(aid, None)
            return
        a = self.agents.get(aid)
        if a is None:
            a = self.agents[aid] = Agent(sid, ev.get("agent_type", ""))
        a.t = now
        if e == "PreToolUse":
            a.state, a.detail = tool_activity(ev)
            a.linger_until = 0
        elif e in ("PostToolUse", "PostToolUseFailure"):
            linger = {"code": 2.5, "search": 2.0}.get(a.state, 0)
            if linger:
                a.linger_until = now + linger
            else:
                a.state, a.detail = "think", "Réfléchit"
        elif e == "Notification":
            a.state, a.detail = "wait", "Attend ton feu vert"

    def on_status(self, body):
        sid = body.get("sid")
        if sid and ("model" in body or "fast" in body or "effort" in body):
            with self.lock:
                s = self.sessions.get(sid)
                if s is None:
                    s = self.sessions[sid] = Session()
                if "fast" in body:
                    s.fast = bool(body["fast"])
                    s.sl_t = time.time()
                if effort_level(body.get("effort")):
                    s.effort = effort_level(body.get("effort"))
                if body.get("model") and not s.pinned:
                    s.model = body["model"]
            self.push()
        rl = body.get("rl") or {}

        def win(k):
            w = rl.get(k) or {}
            p = w.get("used_percentage")
            return (float(p) if p is not None else None), iso_epoch(w.get("resets_at"))

        p5, r5 = win("five_hour")
        p7, r7 = win("seven_day")
        if p5 is None and p7 is None:
            return
        with self.lock:
            self.q_local = {"p5": p5, "r5": r5, "p7": p7, "r7": r7, "t": time.time()}
        self.push()

    # ------------------------------------------------------------- device buttons
    def device_connected(self):
        self.sent_state = self.sent_n = self.sent_q = self.sent_subj = self.sent_m = self.sent_sw = None
        self.push()

    def device_event(self, cmd):
        log("device:", cmd)
        if cmd == "hello":
            self.device_connected()
        elif cmd == "launch":
            threading.Thread(target=self._launch, daemon=True).start()
        elif cmd in ("mic down", "mic up"):
            self.mic_seq += 1
            threading.Thread(target=self._mic, args=(cmd == "mic down", self.mic_seq), daemon=True).start()
        elif cmd == "stop":
            threading.Thread(target=self._stop, daemon=True).start()

    def _launch(self):
        if self.dry:
            log("dry run: would launch", find_claude_cli(), "in", self.last_cwd)
            self.dev.send("cc msg (test) Claude Code serait lancé")
            return
        try:
            r = launch_claude(self.last_cwd)
        except Exception as e:
            r = None
            log("launch failed:", e)
        self.dev.send("cc msg " + clean(r or "Claude Code introuvable sur ce PC"))

    def _mic(self, on, seq):
        """Push-to-talk: Space held in the Claude Code terminal while the board's mic is on. The
        board streams its microphone meanwhile (BoardMic plays it into the virtual cable)."""
        routed = False
        if on and self.board_mic.available():
            routed = self.default_mic.to_cable()     # Claude Code records the default device
            if routed:
                time.sleep(0.15)
        if not on:
            wait = self.board_mic.drain_time()
            if wait:
                time.sleep(wait)        # the last words are still playing into the cable
            if seq != self.mic_seq:
                return                  # pressed again meanwhile: keep holding
        ok = self.desktop.hold_space(on)
        self.mic_on = bool(on and ok)
        self.dev.send(f"cc mic {1 if self.mic_on else 0}")
        if on and not ok:
            self.dev.send("cc msg Aucun terminal Claude Code pour le micro")
            self.default_mic.restore()
        elif on and self.board_mic.available() and not routed:
            log("board mic: the cable could not be made the default recording device")
            self.dev.send("cc msg Micro Windows : choisis Steam Streaming Microphone")
        elif not on:
            time.sleep(1.0)             # Claude Code closes its recording a moment after Space
            if seq == self.mic_seq:
                self.default_mic.restore()

    def _stop(self):
        with self.lock:
            self.halt_until = time.time() + HALT_SECONDS
            for s in self.sessions.values():
                s.state, s.detail, s.linger_until = "idle", "", 0
                s.subj, s.ultra = ("-", ""), False
            self.agents.clear()
        self.desktop.hold_space(False)
        self.mic_seq += 1
        threading.Timer(1.0, self.default_mic.restore).start()
        log(f"EMERGENCY STOP: every session's next hook is denied for {HALT_SECONDS} s")
        n = 0
        try:
            n = self.desktop.interrupt_all()
        except Exception as e:
            log("interrupt failed:", e)
        self.dev.send(f"cc msg Stop envoyé · {n} fenêtre{'s' if n > 1 else ''} interrompue{'s' if n > 1 else ''}")
        self.push()

    # ------------------------------------------------------------- state to the device
    def aggregate(self):
        best = None
        for s in self.sessions.values():
            k = (PRIO.get(s.state, 0), s.t)
            if best is None or k > best[0]:
                best = (k, s)
        return (best[1].state, best[1].detail, best[1]) if best else ("idle", "", None)

    def model_info(self):
        """(session id, name, effort 0-5, fast) of the session in focus."""
        s = self.sessions.get(self.focus_sid)
        if s and s.model:
            self.boot_model = None        # live data from now on
            self.last_model = (model_name(s.model), s.effort, s.fast)
            return self.focus_sid, *self.last_model
        if self.last_model:
            return None, *self.last_model
        if self.boot_model:
            mid, eff, speed = self.boot_model
            lvl = s.effort if s and s.effort else effort_level(eff)
            return None, model_name(mid), lvl, speed == "fast"
        return None, "", s.effort if s else 0, False

    def team(self):
        """Agents with a slot (a finished agent frees its slot, the others keep theirs), the
        slot mask, how many agents there are in all and whether "ultracode" was asked."""
        used = {a.slot for a in self.agents.values() if a.slot is not None}
        for a in sorted(self.agents.values(), key=lambda a: a.t0):
            if a.slot is None and len(used) < SLOTS:
                a.slot = min(set(range(SLOTS)) - used)
                used.add(a.slot)
        shown = sorted((a for a in self.agents.values() if a.slot is not None), key=lambda a: a.slot)
        mask = sum(1 << a.slot for a in shown)
        ultra = any(s.ultra for s in self.sessions.values())
        return shown, mask, len(self.agents), ultra

    def quota(self):
        now = time.time()
        if self.q_local and now - self.q_local["t"] < 900:
            return self.q_local, "L"
        if self.q_account and now - self.q_account["t"] < 900:
            return self.q_account, "A"
        if self.q_local:
            return self.q_local, "L"
        return None, "-"

    def push(self, force=False):
        if not self.dev.connected:
            return
        now = time.time()
        with self.lock:
            st, d, best = self.aggregate()
            subj = best.subj if best else ("-", "")
            n = len(self.sessions)
            q, src = self.quota()
            msid, mname, meff, mfast = self.model_info()
            agents, mask, total, ultra = self.team()
            team = [f"cc a {a.slot} {a.state} {clean(a.detail, 46)}".rstrip() for a in agents]
            team.append(f"cc sw {total} {1 if ultra else 0} {mask}")
        with self.push_lock:
            self._push(force, now, st, d, subj, n, q, src, msid, mname, meff, mfast, team)

    def _push(self, force, now, st, d, subj, n, q, src, msid, mname, meff, mfast, team):
        sv = f"cc sv {subj[0]} {clean(subj[1], 46)}".rstrip() if subj[0] != "-" else "cc sv -"
        if force or sv != self.sent_subj:
            self.dev.send(sv)
            self.sent_subj = sv
        line = f"cc st {st} {clean(d)}".rstrip()
        if force or line != self.sent_state:
            self.dev.send(line)
            self.sent_state = line
        if force or n != self.sent_n:
            self.dev.send(f"cc n {n}")
            self.sent_n = n
        mkey = (mname, meff, mfast)
        if force or mkey != self.sent_m:
            prev = self.sent_m
            # the swap scene only when the same session changed model (not a switch to another session)
            swap = bool(prev and prev[0] and mname and prev[0] != mname and msid and msid == self.sent_m_sid)
            self.dev.send(f"cc m {meff} {1 if mfast else 0} {1 if swap else 0} {clean(mname, 22) or '-'}")
            if prev and prev[0] != mname:
                log(f"model: {prev[0] or '?'} -> {mname or '?'}{' (swap scene)' if swap else ''}")
            self.sent_m = mkey
        if msid:
            self.sent_m_sid = msid       # even when nothing was sent (same model in another session)
        tkey = tuple(team)
        if force or tkey != self.sent_sw:
            for line in team:
                self.dev.send(line)
            self.sent_sw = tkey
        key = (src, q and (q["p5"], q["r5"], q["p7"], q["r7"]))
        if force or key != self.sent_q:
            self.sent_q = key

            def part(p, r):
                if p is None:
                    return "-1 -1"
                if r and r < now:
                    return "0 -1"      # the window has reset since
                return f"{round(p)} {int(r - now) if r else -1}"

            self.dev.send(f"cc q {part(q['p5'], q['r5'])} {part(q['p7'], q['r7'])} {src}" if q
                          else "cc q -1 -1 -1 -1 -")

    def tick(self):
        now = time.time()
        with self.lock:
            for sid, s in list(self.sessions.items()):
                if s.linger_until and now >= s.linger_until:
                    s.state, s.detail = s.after
                    s.linger_until = 0
                if s.state in ("think", "search", "code", "wait") and now - s.t > 600:
                    s.state, s.detail = "idle", ""      # a Stop we never heard of
                if now - s.t > 12 * 3600:
                    del self.sessions[sid]
            for aid, a in list(self.agents.items()):
                if a.linger_until and now >= a.linger_until:
                    a.state, a.detail, a.linger_until = "think", "Réfléchit", 0
                if now - a.t > 600:
                    del self.agents[aid]        # a SubagentStop we never heard of
        full = now - self.last_full > 20
        if full:
            self.last_full = now
        self.push(force=full)
        self.board_mic.idle()
        if self.dev.connected and now - self.last_ping >= 2:
            self.last_ping = now
            self.dev.send("cc ping")
        self._account_poll(now)

    def _account_poll(self, now):
        """Last resort for the gauges: ask the account when no status line reported lately."""
        if self.q_local and now - self.q_local["t"] < 900:
            return
        if now < self.account_next:
            return
        self.account_next = now + 120

        def work():
            try:
                q = account_usage()
                if q:
                    self.q_account = q
                    self.account_fail = 0
                    self.push()
            except Exception as e:
                self.account_fail += 1
                if self.account_fail in (1, 5):
                    log("usage: account request failed:", e)
                if self.account_fail >= 3:
                    self.account_next = time.time() + 900

        threading.Thread(target=work, daemon=True).start()

    def snapshot(self):
        with self.lock:
            st, d, _ = self.aggregate()
            q, src = self.quota()
            msid, mname, meff, mfast = self.model_info()
            agents, mask, total, ultra = self.team()
            return {
                "model": {"name": mname, "effort": meff, "fast": mfast, "session": (msid or "")[:8]},
                "team": {"ultra": ultra, "total": total, "agents": [{"slot": a.slot, "kind": a.kind, "state": a.state,
                                                                      "detail": a.detail}
                                                    for a in agents]},
                "device": {"connected": self.dev.connected, "port": self.dev.port_name},
                "board_mic": {"cable": self.board_mic.available(), "windows_input": self.default_mic.current(),
                              "switched": os.path.exists(self.default_mic.path)},
                "state": st, "detail": d,
                "halted_for": max(0, round(self.halt_until - time.time(), 1)),
                "sessions": {k[:8]: {"state": s.state, "detail": s.detail, "age_s": round(time.time() - s.t)}
                             for k, s in self.sessions.items()},
                "usage": {"source": src, **({k: q[k] for k in ("p5", "r5", "p7", "r7")} if q else {})},
                "claude_cli": find_claude_cli(),
                "launch_cwd": self.last_cwd,
            }


# ====================================================================== HTTP (hooks, status line, tools)
class Handler(BaseHTTPRequestHandler):
    hub = None

    def log_message(self, *a):
        pass

    def _send(self, code, body, ctype="application/json"):
        if not isinstance(body, bytes):
            body = json.dumps(body).encode()
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_POST(self):
        u = urllib.parse.urlparse(self.path)
        n = int(self.headers.get("Content-Length") or 0)
        body = self.rfile.read(n) if n else b""
        try:
            if u.path == "/hook":
                return self._send(200, self.hub.on_hook(json.loads(body or b"{}")))
            if u.path == "/status":
                self.hub.on_status(json.loads(body or b"{}"))
                return self._send(200, {})
            if u.path == "/remote":
                self.hub.dev.send(body.decode().strip())
                return self._send(200, {"ok": self.hub.dev.connected})
            if u.path == "/pause":
                s = float(urllib.parse.parse_qs(u.query).get("s", ["60"])[0])
                self.hub.dev.pause(s)
                return self._send(200, {"paused_for": s})
        except Exception as e:
            return self._send(400, {"error": str(e)})
        self._send(404, {})

    def do_GET(self):
        u = urllib.parse.urlparse(self.path)
        if u.path == "/state":
            return self._send(200, self.hub.snapshot())
        if u.path == "/shot":
            scale = int(urllib.parse.parse_qs(u.query).get("scale", ["2"])[0])
            png = self.hub.dev.screenshot(scale)
            return self._send(200, png, "image/png") if png else self._send(503, {"error": "no device"})
        self._send(404, {})


def run(args):
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", HTTP_PORT), Handler)
    except OSError:
        log(f"port {HTTP_PORT} busy: the bridge is probably already running")
        return 1
    hub = Hub(args)
    Handler.hub = hub
    hub.default_mic.restore()       # left switched by a crash
    p = latest_transcript()
    if p:
        hub.boot_model = transcript_info(p)
    hub.dev.start()

    def ticker():
        while True:
            try:
                hub.tick()
            except Exception as e:
                log("tick error:", e)
            time.sleep(0.25)

    threading.Thread(target=ticker, daemon=True).start()
    cli = find_claude_cli()
    log(f"aiio bridge {VERSION} on 127.0.0.1:{HTTP_PORT} · Claude Code CLI: {cli or 'not found'}")
    if not settings_has_hooks():
        log("hooks not installed yet: run  python tools/claude_bridge.py install")
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        hub.desktop.hold_space(False)
        hub.default_mic.restore()
    return 0


# ====================================================================== install / uninstall
HOOK_EVENTS = ["SessionStart", "SessionEnd", "UserPromptSubmit", "PreToolUse", "PostToolUse", "PostToolUseFailure",
               "Notification", "Stop", "StopFailure", "PreCompact", "SubagentStart", "SubagentStop",
               "PostModelSwitch"]


def settings_path():
    return os.path.join(CLAUDE_DIR, "settings.json")


def py_cmd(script):
    exe = sys.executable
    if IS_WIN and os.path.basename(exe).lower() == "pythonw.exe":
        exe = os.path.join(os.path.dirname(exe), "python.exe")
    q = (lambda p: f'"{p}"' if " " in p else p)
    return f"{q(exe.replace(os.sep, '/'))} -I -S {q(os.path.join(HERE, script).replace(os.sep, '/'))}"


def is_ours(cmd):
    return "claude_hook.py" in cmd or "claude_statusline.py" in cmd


def load_settings():
    p = settings_path()
    if not os.path.exists(p):
        return {}
    return json.load(open(p, encoding="utf-8"))


def save_settings(d):
    p = settings_path()
    if os.path.exists(p):
        shutil.copy2(p, p + ".aiio-backup")
    os.makedirs(os.path.dirname(p), exist_ok=True)
    tmp = p + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, indent=2, ensure_ascii=False)
        f.write("\n")
    os.replace(tmp, p)


def strip_ours(d):
    hooks = d.get("hooks") or {}
    for ev in list(hooks):
        groups = []
        for g in hooks[ev]:
            hs = [h for h in g.get("hooks", []) if not is_ours(h.get("command", ""))]
            if hs:
                groups.append({**g, "hooks": hs})
        if groups:
            hooks[ev] = groups
        else:
            del hooks[ev]
    if "hooks" in d and not d["hooks"]:
        del d["hooks"]


def settings_has_hooks():
    try:
        return any(is_ours(h.get("command", "")) for gs in (load_settings().get("hooks") or {}).values()
                   for g in gs for h in g.get("hooks", []))
    except Exception:
        return False


def autostart_path():
    if IS_WIN:
        return os.path.join(os.environ.get("APPDATA", ""), r"Microsoft\Windows\Start Menu\Programs\Startup",
                            "aiio-bridge.cmd")
    return os.path.expanduser("~/.config/autostart/aiio-bridge.desktop")


def ydotool_hint():
    """Wayland: the microphone button holds Space through ydotool, whose daemon runs as root."""
    if IS_WIN or IS_MAC or not os.environ.get("WAYLAND_DISPLAY"):
        return
    sock = os.environ.get("YDOTOOL_SOCKET") or os.path.join(os.environ.get("XDG_RUNTIME_DIR", "/tmp"), ".ydotool_socket")
    if shutil.which("ydotool") and os.path.exists(sock):
        print("  Wayland: ydotool is ready for the microphone button")
        return
    print("  Wayland: the microphone button needs ydotool (version 1.x) and its daemon, ydotoold.")
    if not shutil.which("ydotool"):
        print("    install the ydotool package, then run install again")
        return
    uid, gid = os.getuid(), os.getgid()
    print("    ydotoold must run as root with a socket you own. With the systemd unit of the package:")
    print("      sudo mkdir -p /etc/systemd/system/ydotool.service.d")
    print("      printf '[Unit]\\nStartLimitIntervalSec=0\\n[Service]\\nExecStart=\\n"
          f"ExecStart={shutil.which('ydotoold') or '/usr/bin/ydotoold'} -p {sock} -o {uid}:{gid}\\nRestartSec=2\\n' "
          "| sudo tee /etc/systemd/system/ydotool.service.d/user-socket.conf")
    print("      sudo systemctl daemon-reload && sudo systemctl enable --now ydotool")


def install(args):
    d = load_settings()
    strip_ours(d)
    hooks = d.setdefault("hooks", {})
    cmd = py_cmd("claude_hook.py")
    for ev in HOOK_EVENTS:
        hooks.setdefault(ev, []).append({"hooks": [{"type": "command", "command": cmd, "timeout": 5}]})
    sl = d.get("statusLine")
    prev = os.path.join(CLAUDE_DIR, "aiio_statusline_prev.json")
    if sl and not is_ours(sl.get("command", "")):
        json.dump(sl, open(prev, "w", encoding="utf-8"))
        print("  your status line is kept: it now runs through claude_statusline.py")
    d["statusLine"] = {"type": "command", "command": py_cmd("claude_statusline.py")}
    if "voice" not in d:
        d["voice"] = {"enabled": True}
        print("  voice dictation enabled (hold Space, or the device microphone button)")
    save_settings(d)
    print(f"  hooks for {len(HOOK_EVENTS)} events and the status line added to {settings_path()}")
    if args.autostart:
        p = autostart_path()
        os.makedirs(os.path.dirname(p), exist_ok=True)
        if IS_WIN:
            pyw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
            with open(p, "w", encoding="utf-8") as f:
                f.write(f'@start "" "{pyw}" "{os.path.abspath(__file__)}"\n')
        else:
            with open(p, "w", encoding="utf-8") as f:
                f.write("[Desktop Entry]\nType=Application\nName=aiio bridge\n"
                        f"Exec={sys.executable} {os.path.abspath(__file__)}\nX-GNOME-Autostart-enabled=true\n")
        print(f"  the bridge starts at login: {p}")
    ydotool_hint()
    print("Restart open Claude Code sessions so they pick up the hooks.")
    return 0


def uninstall(args):
    d = load_settings()
    strip_ours(d)
    prev = os.path.join(CLAUDE_DIR, "aiio_statusline_prev.json")
    if is_ours((d.get("statusLine") or {}).get("command", "")):
        if os.path.exists(prev):
            d["statusLine"] = json.load(open(prev, encoding="utf-8"))
            os.remove(prev)
        else:
            del d["statusLine"]
    save_settings(d)
    if os.path.exists(autostart_path()):
        os.remove(autostart_path())
    print("aiio hooks, status line and autostart removed (voice setting left as is).")
    return 0


# ====================================================================== client commands
def http(method, path, body=None, timeout=60):
    req = urllib.request.Request(f"http://127.0.0.1:{HTTP_PORT}{path}", method=method,
                                 data=json.dumps(body).encode() if body is not None else None)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read()


def demo(args):
    sid = "demo-" + str(int(time.time()))
    steps = [
        ("SessionStart", {}, 1.5), ("UserPromptSubmit", {}, 6),
        ("PreToolUse", {"tool": "Read", "file_path": "main/apps/app_claude.c"}, 3), ("PostToolUse", {}, 1),
        ("PreToolUse", {"tool": "WebSearch", "query": "lvgl 9 canvas pixel art"}, 7), ("PostToolUse", {}, 3),
        ("PreToolUse", {"tool": "Edit", "file_path": "main/apps/app_claude.c"}, 8), ("PostToolUse", {}, 3),
        ("PreToolUse", {"tool": "Bash", "command": "idf.py build"}, 2),
        ("Notification", {"notification_type": "permission_prompt", "message": "Claude needs your permission"}, 6),
        ("PostToolUse", {}, 3), ("Stop", {}, 5), ("SessionEnd", {}, 0),
    ]
    for e, extra, wait in steps:
        print(f"  {e} {extra.get('tool', '')}")
        http("POST", "/hook", {"e": e, "sid": sid, **extra})
        time.sleep(wait)
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", nargs="?", default="run",
                    choices=["run", "install", "uninstall", "demo", "state", "shot", "pause"])
    ap.add_argument("rest", nargs="*")
    ap.add_argument("--port", help="serial port (default: find the aiio board)")
    ap.add_argument("--cwd", help="folder for the launch button (default: the last session's folder)")
    ap.add_argument("--autostart", action="store_true", help="install: start the bridge at login")
    ap.add_argument("--dry", action="store_true", help="test mode: log the launch / mic / stop actions, send no keys")
    args = ap.parse_args()
    if args.cmd == "run":
        return run(args)
    if args.cmd == "install":
        return install(args)
    if args.cmd == "uninstall":
        return uninstall(args)
    try:
        if args.cmd == "demo":
            return demo(args)
        if args.cmd == "state":
            print(json.dumps(json.loads(http("GET", "/state")), indent=2, ensure_ascii=False))
        elif args.cmd == "shot":
            out = args.rest[0] if args.rest else "shot.png"
            scale = args.rest[1] if len(args.rest) > 1 else "2"
            open(out, "wb").write(http("GET", f"/shot?scale={scale}"))
            print("saved", out)
        elif args.cmd == "pause":
            s = args.rest[0] if args.rest else "60"
            http("POST", f"/pause?s={s}", {})
            print(f"USB port released for {s} s")
    except OSError as e:
        print("bridge not reachable:", e)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
