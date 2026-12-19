import os
import sys
import time
import json
import hashlib
import platform
import uuid
import base64
import secrets
import random
import string
import asyncio
import threading
import re
import traceback
import urllib.request
import urllib.error
from urllib.parse import urlparse
from concurrent.futures import ThreadPoolExecutor

try:
    import requests
except ImportError:
    requests = None

try:
    import curl_cffi
    from curl_cffi.requests import AsyncSession as CffiAsyncSession
    HAS_CURL_CFFI = True
except Exception:
    curl_cffi = None
    CffiAsyncSession = None
    HAS_CURL_CFFI = False

try:
    import tls_client
    HAS_TLS_CLIENT = True
except Exception:
    tls_client = None
    HAS_TLS_CLIENT = False

try:
    import webview
    HAS_WEBVIEW = True
except Exception:
    webview = None
    HAS_WEBVIEW = False

APP_NAME = "AETHYX AIO"
APP_VERSION = "1.0.0"
AUTH_API_BASE = "https://gmfzrx1610.apps.bot-hosting.cloud/v1"
AUTH_TIMEOUT = 10
GLOBAL_STOP = threading.Event()

UA_CHROME = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)


def _data_dir():
    if getattr(sys, "frozen", False):
        if sys.platform == "darwin":
            base = os.path.expanduser("~/Library/Application Support/AETHYX AIO")
        elif sys.platform == "win32":
            base = os.path.join(os.environ.get("APPDATA", os.path.expanduser("~")), "AETHYX AIO")
        else:
            base = os.path.expanduser("~/.config/aethyx-aio")
    else:
        try:
            base = os.path.dirname(os.path.abspath(__file__))
        except NameError:
            base = os.getcwd()
    try:
        os.makedirs(base, exist_ok=True)
    except Exception:
        base = os.getcwd()
    return base


BASE = _data_dir()
AUTH_FILE = os.path.join(BASE, "auth.dat")
TOKENS_FILE = os.path.join(BASE, "tokens.txt")
PROXIES_FILE = os.path.join(BASE, "proxies.txt")
ERROR_LOG = os.path.join(BASE, "error.log")


def _log_exc(t, v, tb):
    try:
        with open(ERROR_LOG, "a", encoding="utf-8") as f:
            f.write("\n" + "=" * 60 + "\n[" + time.strftime("%H:%M:%S") + "]\n")
            traceback.print_exception(t, v, tb, file=f)
    except Exception:
        pass


sys.excepthook = _log_exc

try:
    if sys.stdout and hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    if sys.stderr and hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass


def _win_machine_guid():
    try:
        import winreg
        with winreg.OpenKey(winreg.HKEY_LOCAL_MACHINE, r"SOFTWARE\Microsoft\Cryptography") as k:
            v, _ = winreg.QueryValueEx(k, "MachineGuid")
            return str(v).strip()
    except Exception:
        return ""


def _mac_platform_uuid():
    try:
        import subprocess
        out = subprocess.check_output(
            ["ioreg", "-rd1", "-c", "IOPlatformExpertDevice"],
            stderr=subprocess.DEVNULL,
            timeout=5,
        ).decode("utf-8", "ignore")
        for line in out.splitlines():
            if "IOPlatformUUID" in line:
                parts = line.split('"')
                if len(parts) >= 4:
                    return parts[-2].strip()
    except Exception:
        pass
    return ""


def get_hwid():
    primary = ""
    if sys.platform == "win32":
        primary = _win_machine_guid()
    elif sys.platform == "darwin":
        primary = _mac_platform_uuid()
    if primary:
        raw = ("aethyx-v2|" + primary).encode("utf-8", "ignore")
    else:
        parts = [
            platform.node() or "",
            str(uuid.getnode()),
            platform.system() or "",
        ]
        raw = ("aethyx-v2|" + "|".join(parts)).encode("utf-8", "ignore")
    return hashlib.sha256(raw).hexdigest()[:16].upper()


def format_hwid(hwid):
    h = (hwid or "").upper()
    groups = [h[i:i + 4] for i in range(0, len(h), 4)]
    return "-".join(groups[:4])


def _derive_local_key(hwid):
    return hashlib.sha256(("aethyx-v1::" + hwid).encode("utf-8")).digest()


def _xor_stream(data, key):
    out = bytearray(len(data))
    klen = len(key)
    for i, b in enumerate(data):
        out[i] = b ^ key[i % klen]
    return bytes(out)


def _seal(payload, hwid):
    raw = json.dumps(payload).encode("utf-8")
    key = _derive_local_key(hwid)
    return base64.b64encode(_xor_stream(raw, key)).decode("ascii")


def _unseal(token, hwid):
    try:
        encrypted = base64.b64decode(token.encode("ascii"))
        key = _derive_local_key(hwid)
        raw = _xor_stream(encrypted, key).decode("utf-8")
        data = json.loads(raw)
        return data if isinstance(data, dict) else None
    except Exception:
        return None


def _http_post(path, body, timeout=AUTH_TIMEOUT):
    url = AUTH_API_BASE + path
    data = json.dumps(body).encode("utf-8")
    headers = {
        "Content-Type": "application/json",
        "Accept": "application/json",
        "User-Agent": "AETHYX/" + APP_VERSION,
        "X-Client-Version": APP_VERSION,
        "X-Client-Platform": platform.system().lower(),
    }
    req = urllib.request.Request(url, data=data, headers=headers, method="POST")
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read().decode("utf-8", "replace")
            try:
                return resp.status, (json.loads(raw) if raw else {})
            except Exception:
                return resp.status, {"error": "bad_json"}
    except urllib.error.HTTPError as e:
        raw = ""
        try:
            raw = e.read().decode("utf-8", "replace")
        except Exception:
            pass
        try:
            return e.code, json.loads(raw)
        except Exception:
            return e.code, {"error": "http_" + str(e.code)}
    except Exception as e:
        return 0, {"error": "network_" + type(e).__name__}


class AuthManager:
    def __init__(self, hwid):
        self.hwid = hwid
        self.token = None
        self.expires_at = 0
        self.user = None
        self._lock = threading.RLock()
        self._load()

    def _load(self):
        try:
            if not os.path.exists(AUTH_FILE):
                return
            with open(AUTH_FILE, "r", encoding="utf-8") as f:
                sealed = f.read().strip()
            if not sealed:
                return
            data = _unseal(sealed, self.hwid)
            if not data:
                return
            self.token = data.get("token")
            self.expires_at = int(data.get("expires_at", 0) or 0)
            self.user = data.get("user")
        except Exception:
            self.token = None
            self.expires_at = 0
            self.user = None

    def _save(self):
        try:
            payload = {
                "token": self.token,
                "expires_at": self.expires_at,
                "user": self.user,
            }
            tmp = AUTH_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(_seal(payload, self.hwid))
            try:
                os.chmod(tmp, 0o600)
            except Exception:
                pass
            os.replace(tmp, AUTH_FILE)
        except Exception:
            pass

    def _clear_file(self):
        try:
            if os.path.exists(AUTH_FILE):
                os.remove(AUTH_FILE)
        except Exception:
            pass

    def login(self, key):
        key = (key or "").strip()
        if not key:
            return False, "empty_key"
        if len(key) > 128:
            return False, "invalid_key"
        with self._lock:
            status, body = _http_post("/auth/login", {
                "key": key,
                "hwid": self.hwid,
                "version": APP_VERSION,
            })
            if status == 0:
                return False, body.get("error", "network_error")
            if status == 429:
                return False, "rate_limited"
            if status != 200:
                return False, body.get("error", "login_failed")
            token = body.get("token")
            if not token or not isinstance(token, str):
                return False, "bad_response"
            self.token = token
            self.expires_at = int(body.get("expires_at", 0) or 0)
            self.user = body.get("user") or {}
            self._save()
            return True, "ok"

    def reset_hwid(self, key):
        key = (key or "").strip()
        if not key:
            return False, "empty_key"
        with self._lock:
            status, body = _http_post("/auth/reset-hwid", {"key": key})
            if status == 200:
                self.logout()
                return True, body.get("note", "ok")
            return False, body.get("error", "reset_failed")

    def logout(self):
        with self._lock:
            if self.token:
                try:
                    _http_post("/auth/logout", {"token": self.token, "hwid": self.hwid}, timeout=4)
                except Exception:
                    pass
            self.token = None
            self.expires_at = 0
            self.user = None
            self._clear_file()

    def refresh(self):
        with self._lock:
            if not self.token:
                return False, "no_token"
            status, body = _http_post("/auth/refresh", {
                "token": self.token,
                "hwid": self.hwid,
            })
            if status != 200:
                if status in (401, 403):
                    self.logout()
                return False, body.get("error", "refresh_failed")
            new_token = body.get("token")
            if new_token:
                self.token = new_token
            self.expires_at = int(body.get("expires_at", self.expires_at) or self.expires_at)
            if body.get("user"):
                self.user = body.get("user")
            self._save()
            return True, "ok"

    def validate(self):
        with self._lock:
            if not self.token:
                return False, "no_token"
            if self.expires_at and time.time() >= self.expires_at:
                self.logout()
                return False, "expired"
            if self.expires_at and self.expires_at - time.time() < 300:
                ok, _ = self.refresh()
                if ok:
                    return True, "refreshed"
                return False, "refresh_failed"
            status, body = _http_post("/auth/validate", {
                "token": self.token,
                "hwid": self.hwid,
            })
            if status == 200 and body.get("valid"):
                self.expires_at = int(body.get("expires_at", self.expires_at) or self.expires_at)
                return True, "ok"
            if status in (401, 403):
                self.logout()
                return False, "invalid"
            if status == 0:
                if self.expires_at and time.time() < self.expires_at:
                    return True, "offline_grace"
                return False, "network_error"
            return False, "unknown_error"

    def is_authenticated_local(self):
        with self._lock:
            if not self.token:
                return False
            if self.expires_at and time.time() >= self.expires_at:
                return False
            return True

    def status(self):
        with self._lock:
            return {
                "authenticated": self.is_authenticated_local(),
                "user": self.user,
                "expires_at": self.expires_at,
                "hwid": self.hwid,
                "hwid_formatted": format_hwid(self.hwid),
            }


_sess_lock = threading.RLock()
_sessions = {}


def get_session(sid):
    sid = sid or "main"
    with _sess_lock:
        if sid not in _sessions:
            _sessions[sid] = {
                "stop": threading.Event(),
                "lock": False,
                "status": "",
                "service": "",
                "logs": [],
                "loglock": threading.Lock(),
                "stats": {
                    "views": 0,
                    "fails": 0,
                    "done": 0,
                    "target": 0,
                    "tokens": 0,
                    "proxies": 0,
                    "channel": "",
                    "channel_status": "Ready",
                },
            }
        return _sessions[sid]


def push_log(sid, msg, kind="info"):
    s = get_session(sid)
    stamp = time.strftime("%H:%M:%S")
    with s["loglock"]:
        s["logs"].append({"ts": stamp, "msg": str(msg), "kind": kind})
        if len(s["logs"]) > 1500:
            s["logs"] = s["logs"][-1500:]


def poll_logs(sid):
    s = get_session(sid)
    with s["loglock"]:
        out = s["logs"][:]
        s["logs"].clear()
    return out


def set_status(sid, msg, service=None):
    s = get_session(sid)
    s["status"] = msg or ""
    if service is not None:
        s["service"] = service


def poll_status(sid):
    s = get_session(sid)
    return {"status": s["status"], "service": s["service"]}


def update_stats(sid, **kw):
    get_session(sid)["stats"].update(kw)


def _count_tokens():
    if not os.path.exists(TOKENS_FILE):
        return 0
    try:
        with open(TOKENS_FILE, "r", encoding="utf-8", errors="ignore") as f:
            return sum(1 for line in f if line.strip())
    except Exception:
        return 0


def _count_proxies():
    if not os.path.exists(PROXIES_FILE):
        return 0
    try:
        with open(PROXIES_FILE, "r", encoding="utf-8", errors="ignore") as f:
            return sum(1 for line in f if line.strip() and not line.strip().startswith("#"))
    except Exception:
        return 0


def poll_stats(sid):
    s = get_session(sid)
    st = dict(s["stats"])
    st["tokens"] = _count_tokens()
    st["proxies"] = _count_proxies()
    return st


def acquire_job(sid):
    with _sess_lock:
        s = get_session(sid)
        if s["lock"]:
            return False
        s["lock"] = True
        s["stop"] = threading.Event()
        return True


def release_job(sid):
    with _sess_lock:
        s = get_session(sid)
        s["lock"] = False
        s["status"] = ""


def user_stop(sid):
    return get_session(sid)["stop"]


def _normalize_proxy(raw):
    raw = (raw or "").strip()
    if not raw:
        return None
    if raw.startswith(("http://", "https://", "socks4://", "socks5://")):
        return raw
    if "@" in raw:
        return "http://" + raw
    parts = raw.split(":")
    if len(parts) == 2:
        return "http://" + raw
    if len(parts) == 4:
        ip, port, usr, pwd = parts
        return f"http://{usr}:{pwd}@{ip}:{port}"
    return "http://" + raw


def load_proxy_pool():
    out = []
    if os.path.exists(PROXIES_FILE):
        try:
            with open(PROXIES_FILE, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    line = line.strip()
                    if line and not line.startswith("#"):
                        p = _normalize_proxy(line)
                        if p:
                            out.append(p)
        except Exception:
            pass
    return list(dict.fromkeys(out))


class TokenPool:
    def __init__(self, path, cooldown=6.0):
        self.path = path
        self.cooldown = cooldown
        self.lock = threading.Lock()
        self.tokens = []
        self.dead = set()
        self.cooldowns = {}
        self.load()

    def load(self):
        out = []
        seen = set()
        if os.path.exists(self.path):
            try:
                with open(self.path, "r", encoding="utf-8", errors="ignore") as f:
                    for line in f:
                        line = line.strip()
                        if not line:
                            continue
                        t = line
                        if t.startswith("{"):
                            try:
                                t = json.loads(line).get("token") or ""
                            except Exception:
                                t = ""
                        if "|" in t:
                            t = t.split("|", 1)[1]
                        t = t.strip()
                        if t.lower().startswith("bearer "):
                            t = t[7:].strip()
                        if t and t not in seen:
                            seen.add(t)
                            out.append(t)
            except Exception:
                pass
        with self.lock:
            self.tokens = out
        return len(out)

    def get(self, exclude=None):
        exclude = exclude or set()
        now = time.time()
        with self.lock:
            cands = [
                t for t in self.tokens
                if t not in self.dead and t not in exclude and self.cooldowns.get(t, 0) <= now
            ]
            if not cands:
                return None
            return random.choice(cands)

    def mark_dead(self, token):
        with self.lock:
            self.dead.add(token)

    def penalize(self, token, seconds):
        with self.lock:
            self.cooldowns[token] = time.time() + seconds


def _kick_session(proxy=None):
    if HAS_TLS_CLIENT and tls_client is not None:
        try:
            s = tls_client.Session(client_identifier="chrome_131", random_tls_extension_order=True)
            if proxy:
                s.proxies = {"http": proxy, "https": proxy}
            return s, True
        except Exception:
            pass
    if requests:
        s = requests.Session()
        if proxy:
            s.proxies = {"http": proxy, "https": proxy}
        s.headers.update({"User-Agent": UA_CHROME})
        return s, False
    return None, False


def _kick_headers(token=None):
    h = {
        "accept": "application/json, text/plain, */*",
        "accept-language": "en-US,en;q=0.9",
        "content-type": "application/json",
        "origin": "https://kick.com",
        "referer": "https://kick.com/",
        "user-agent": UA_CHROME,
    }
    if token:
        h["authorization"] = f"Bearer {token}"
        h["x-xsrf-token"] = token
    return h


def kick_lookup_channel(slug, proxy=None):
    if not requests:
        return None
    clean = (slug or "").strip().lower().lstrip("@").split("/")[-1]
    if not clean:
        return None
    proxies = {"http": proxy, "https": proxy} if proxy else None
    try:
        r = requests.get(
            f"https://kick.com/api/v2/channels/{clean}",
            headers={"User-Agent": UA_CHROME, "Accept": "application/json"},
            proxies=proxies,
            timeout=10,
        )
        if r.status_code != 200:
            return None
        d = r.json()
        livestream = d.get("livestream") or {}
        return {
            "id": d.get("id"),
            "slug": d.get("slug") or clean,
            "username": d.get("username") or clean,
            "followers": d.get("followers_count", 0),
            "is_live": bool(livestream.get("is_live")),
            "viewers": livestream.get("viewer_count", 0) or d.get("viewer_count", 0),
            "session_title": livestream.get("session_title") or "Offline",
            "chatroom_id": (d.get("chatroom") or {}).get("id"),
        }
    except Exception:
        return None


def _kick_get_channel_id(sess, native, username, proxy=None):
    url = f"https://kick.com/api/v2/channels/{username}"
    headers = {"user-agent": UA_CHROME, "accept": "application/json"}
    for _ in range(3):
        try:
            kw = {"headers": headers}
            kw["timeout_seconds" if native else "timeout"] = 15
            r = sess.get(url, **kw)
            if r.status_code == 200:
                return r.json()["id"]
        except Exception:
            pass
        time.sleep(0.7)
    return 0


def _follow_job(sid, username, amount, threads, stop_event, use_proxy):
    clean = username.strip().lower().lstrip("@")
    push_log(sid, f"Starting Follow Bot → {clean} ({amount} follows, {threads} threads)", "info")
    proxy_pool = load_proxy_pool() if use_proxy else []
    pool = TokenPool(TOKENS_FILE)
    if not pool.tokens:
        push_log(sid, "No tokens found in tokens.txt — aborting", "err")
        return
    push_log(sid, f"Loaded {len(pool.tokens)} tokens" + (f", {len(proxy_pool)} proxies" if proxy_pool else ", direct mode"), "info")
    proxy = random.choice(proxy_pool) if proxy_pool else None
    sess, native = _kick_session(proxy)
    if not sess:
        push_log(sid, "Failed to create HTTP session", "err")
        return
    channel_id = _kick_get_channel_id(sess, native, clean, proxy)
    if not channel_id:
        push_log(sid, f"Channel not found: {clean}", "err")
        return
    update_stats(sid, channel=clean, channel_status="Live", views=0, fails=0, done=0, target=amount)
    push_log(sid, f"Channel ID {channel_id} resolved", "ok")

    counters = {"ok": 0, "fail": 0}
    ep_mode = [0]
    ep_lock = threading.Lock()
    stats_lock = threading.Lock()

    def send_follow(sess_obj, native_flag):
        for _ in range(6):
            if stop_event.is_set():
                return False
            token = pool.get()
            if not token:
                return False
            cur = ep_mode[0]
            if cur == 0:
                url = f"https://kick.com/api/v1/channels/{channel_id}/follow"
                payload = {"follow": True}
            else:
                url = "https://kick.com/api/v1/channels/user/subscribe"
                payload = {"channel_id": channel_id}
            try:
                kw = {"headers": _kick_headers(token), "json": payload}
                kw["timeout_seconds" if native_flag else "timeout"] = 15
                r = sess_obj.post(url, **kw)
                sc = r.status_code
                body = (r.text or "").lower()
            except Exception:
                continue
            if sc in (200, 201, 204):
                with ep_lock:
                    ep_mode[0] = cur
                with stats_lock:
                    counters["ok"] += 1
                    n = counters["ok"]
                update_stats(sid, views=n, fails=counters["fail"], done=counters["ok"] + counters["fail"])
                push_log(sid, f"✓ Follow #{n} sent → {clean}", "ok")
                return True
            if sc in (404, 405):
                with ep_lock:
                    ep_mode[0] = 1 - cur
                continue
            if sc in (401, 403):
                pool.mark_dead(token)
                continue
            if sc == 429:
                time.sleep(random.uniform(1.5, 3.0))
                continue
            if sc in (400, 409) and "already" in body:
                with stats_lock:
                    counters["ok"] += 1
                update_stats(sid, views=counters["ok"])
                return True
        with stats_lock:
            counters["fail"] += 1
        update_stats(sid, fails=counters["fail"], done=counters["ok"] + counters["fail"])
        return False

    def worker(count):
        time.sleep(random.uniform(0, 0.4))
        w_proxy = random.choice(proxy_pool) if proxy_pool else None
        w_sess, w_native = _kick_session(w_proxy)
        if not w_sess:
            return
        for _ in range(count):
            if stop_event.is_set():
                return
            send_follow(w_sess, w_native)
            time.sleep(random.uniform(0.05, 0.2))

    nthreads = max(1, min(threads, amount))
    per = amount // nthreads
    try:
        with ThreadPoolExecutor(max_workers=nthreads) as ex:
            futs = [ex.submit(worker, per + (1 if i < amount % nthreads else 0)) for i in range(nthreads)]
            for f in futs:
                try:
                    f.result()
                except Exception:
                    pass
    except Exception as e:
        push_log(sid, f"Worker error: {str(e)[:80]}", "err")
    push_log(sid, f"Follow Bot finished: {counters['ok']} sent, {counters['fail']} failed", "ok")


def _chat_job(sid, username, messages, amount, threads, stop_event, use_proxy):
    clean = username.strip().lower().lstrip("@")
    push_log(sid, f"Starting Chat Spam → {clean} ({amount} msgs, {threads} threads)", "info")
    pool = TokenPool(TOKENS_FILE, cooldown=6.0)
    if not pool.tokens:
        push_log(sid, "No tokens found in tokens.txt — aborting", "err")
        return
    push_log(sid, f"Loaded {len(pool.tokens)} tokens, {len(messages)} message variants", "info")
    proxy_pool = load_proxy_pool() if use_proxy else []
    proxy = random.choice(proxy_pool) if proxy_pool else None
    sess, native = _kick_session(proxy)
    if not sess:
        push_log(sid, "Failed to create HTTP session", "err")
        return
    kw = {"headers": {"User-Agent": UA_CHROME, "Accept": "application/json"}}
    kw["timeout_seconds" if native else "timeout"] = 15
    try:
        r = sess.get(f"https://kick.com/api/v2/channels/{clean}/chatroom", **kw)
        if r.status_code != 200:
            push_log(sid, f"Chatroom lookup failed: HTTP {r.status_code}", "err")
            return
        cid = int(r.json()["id"])
    except Exception as e:
        push_log(sid, f"Chatroom lookup error: {str(e)[:80]}", "err")
        return
    update_stats(sid, channel=clean, channel_status="Live", views=0, fails=0, done=0, target=amount)
    push_log(sid, f"Chatroom ID {cid} resolved", "ok")

    counters = {"ok": 0, "fail": 0, "done": 0}
    lock = threading.Lock()
    remaining = [amount]

    def worker():
        w_proxy = random.choice(proxy_pool) if proxy_pool else None
        s, n = _kick_session(w_proxy)
        if not s:
            return
        while not stop_event.is_set():
            with lock:
                if remaining[0] <= 0:
                    return
                remaining[0] -= 1
            msg = random.choice(messages)
            delivered = False
            tried = set()
            for _ in range(4):
                if stop_event.is_set():
                    break
                token = pool.get(exclude=tried)
                if not token:
                    break
                tried.add(token)
                body = json.dumps({"content": msg, "type": "message"})
                headers = _kick_headers(token)
                try:
                    kw2 = {"headers": headers, "data": body}
                    kw2["timeout_seconds" if n else "timeout"] = 10
                    r = s.post(f"https://kick.com/api/v2/messages/send/{cid}", **kw2)
                    sc = r.status_code
                except Exception:
                    sc = 0
                if sc == 200:
                    with lock:
                        counters["ok"] += 1
                        counters["done"] += 1
                        cnt = counters["ok"]
                    update_stats(sid, views=counters["ok"], done=counters["done"], fails=counters["fail"])
                    push_log(sid, f"✓ #{cnt} → {clean}: {msg}", "chat")
                    delivered = True
                    break
                if sc in (401, 403):
                    pool.mark_dead(token)
                    continue
                if sc == 429:
                    pool.penalize(token, 8.0)
                    continue
            if not delivered:
                with lock:
                    counters["fail"] += 1
                    counters["done"] += 1
                update_stats(sid, fails=counters["fail"], done=counters["done"])
                push_log(sid, f"✗ Message failed → {clean}", "err")
            time.sleep(random.uniform(0.05, 0.15))

    nthreads = max(1, min(threads, amount))
    try:
        with ThreadPoolExecutor(max_workers=nthreads) as ex:
            futs = [ex.submit(worker) for _ in range(nthreads)]
            for f in futs:
                try:
                    f.result()
                except Exception:
                    pass
    except Exception as e:
        push_log(sid, f"Worker error: {str(e)[:80]}", "err")
    push_log(sid, f"Chat Spam finished: {counters['ok']} delivered, {counters['fail']} failed", "ok")


SITE = "https://kick.com"
DEFAULT_BASE = "/149e9513-01fa-4fb0-aad4-566afd725d1b/2d206a39-8ed7-437e-a3be-862e0f06eea3"
KASADA_VERSION = "j-1.2.1020"
XOR_KEY = "c139db69-c5a0-413e-8b58-90785319bc49"
POW_SEED = "tp-v2-input"
POW_DIFFICULTY = 10
POW_ROUNDS = 2


def xor_encrypt(plaintext, key=XOR_KEY):
    kl = len(key)
    return "".join(chr(ord(ch) ^ ord(key[i % kl])) for i, ch in enumerate(plaintext))


def encode_payload(data):
    return base64.b64encode(
        xor_encrypt(json.dumps(data, separators=(",", ":"))).encode("latin-1")
    ).decode("ascii")


def build_fingerprint(user_agent=UA_CHROME):
    return {
        "userAgent": user_agent,
        "platform": "Win32",
        "language": "en-US",
        "languages": ["en-US", "en"],
        "cookieEnabled": True,
        "doNotTrack": None,
        "hardwareConcurrency": random.choice([4, 8, 12, 16]),
        "deviceMemory": random.choice([4, 8, 16]),
        "maxTouchPoints": 0,
        "screenWidth": 1920,
        "screenHeight": 1080,
        "outerWidth": 1920,
        "outerHeight": 1040,
        "colorDepth": 24,
        "pixelRatio": 1,
        "webglVendor": "Google Inc. (NVIDIA)",
        "webglRenderer": "ANGLE (NVIDIA, NVIDIA GeForce RTX 3060 Direct3D11 vs_5_0 ps_5_0, D3D11)",
        "webglVersion": "WebGL 1.0 (OpenGL ES 2.0 Chromium)",
        "canvasHash": hashlib.md5(f"canvas-fp-{user_agent}-{int(time.time())}".encode()).hexdigest(),
        "timezone": "America/New_York",
        "timezoneOffset": 300,
        "timestamp": int(time.time() * 1000),
        "webdriver": False,
        "chrome": True,
        "version": KASADA_VERSION,
    }


def solve_pow(max_attempts=500000):
    start = time.time()
    st_ms = int(start * 1000)
    full, rem = POW_DIFFICULTY // 8, POW_DIFFICULTY % 8
    mask = 0xFF << (8 - rem) if rem else 0
    answers = []
    total_attempts = 0
    nonce = None
    last_rst = st_ms
    pow_start = time.time()
    for rnd in range(POW_ROUNDS):
        round_start = time.time()
        last_rst = int(round_start * 1000)
        seed = POW_SEED if rnd == 0 else hashlib.sha256((POW_SEED + nonce).encode()).hexdigest()
        found = None
        for attempt in range(1, max_attempts + 1):
            cand = "".join(random.choice("0123456789abcdef") for _ in range(32))
            np_ = cand[:16]
            cur = hashlib.sha256((seed + np_).encode()).hexdigest()
            hb = bytes.fromhex(cur)
            ok = all(b == 0 for b in hb[:full])
            if ok and rem and hb[full] & mask:
                ok = False
            if ok:
                found = (cand, attempt)
                break
        if not found:
            raise RuntimeError("PoW failed")
        nonce, att = found
        total_attempts += att
        answers.append(max(1, int((time.time() - round_start) * 1000)))
    end = time.time()
    return {
        "workTime": int(end * 1000),
        "id": nonce,
        "answers": answers,
        "duration": round((end - pow_start) * 1000, 1),
        "d": total_attempts,
        "st": st_ms,
        "rst": last_rst,
    }


class _FallbackAsyncResponse:
    def __init__(self, status_code, text, headers):
        self.status_code = status_code
        self.text = text
        self.headers = headers or {}


class _FallbackAsyncSession:
    def __init__(self, impersonate="chrome131"):
        self.headers = {"User-Agent": UA_CHROME}
        self.proxies = None
        self._sess = requests.Session()

    async def get(self, url, timeout=12, headers=None, **kw):
        h = dict(self.headers)
        if headers:
            h.update(headers)
        def _do():
            return self._sess.get(url, headers=h, proxies=self.proxies, timeout=timeout)
        r = await asyncio.to_thread(_do)
        return _FallbackAsyncResponse(r.status_code, r.text, dict(r.headers))

    async def post(self, url, data=None, json=None, timeout=12, headers=None, **kw):
        h = dict(self.headers)
        if headers:
            h.update(headers)
        def _do():
            return self._sess.post(url, data=data, json=json, headers=h, proxies=self.proxies, timeout=timeout)
        r = await asyncio.to_thread(_do)
        return _FallbackAsyncResponse(r.status_code, r.text, dict(r.headers))

    async def close(self):
        try:
            self._sess.close()
        except Exception:
            pass


class KasadaSolver:
    _base_cache = None

    def __init__(self, site=SITE, base_path=None, version=KASADA_VERSION, proxy=None, chrome="chrome131", user_agent=None):
        self.site = site.rstrip("/")
        self.parsed = urlparse(self.site)
        self.base_url = f"{self.parsed.scheme}://{self.parsed.netloc}"
        self.version = version
        self.user_agent = user_agent or UA_CHROME
        self.proxy = proxy
        self.chrome = chrome
        self.base_path = (base_path or DEFAULT_BASE).rstrip("/")
        self.session = None
        if HAS_CURL_CFFI and CffiAsyncSession is not None:
            for prof in (chrome, "chrome124", "chrome120", "chrome110"):
                try:
                    s = CffiAsyncSession(impersonate=prof)
                    s.headers["User-Agent"] = self.user_agent
                    if proxy:
                        s.proxies = {"http": proxy, "https": proxy}
                    self.session = s
                    break
                except Exception:
                    continue
        if self.session is None:
            self.session = _FallbackAsyncSession(impersonate=self.chrome)
            if proxy:
                self.session.proxies = {"http": proxy, "https": proxy}
        self.ct = None
        self.h = None
        self.fc = None
        self.st = None
        self.ct_expiry = 0

    async def detect_base_path(self):
        if KasadaSolver._base_cache:
            self.base_path = KasadaSolver._base_cache
            return self.base_path
        try:
            r = await self.session.get(self.site + "/", timeout=12)
            m = re.search(r'src="([^"]*/p\.js[^"]*)"', r.text)
            if m:
                src = m.group(1)
                p = urlparse(src).path if src.startswith("http") else src.split("?")[0]
                if p.endswith("/p.js"):
                    self.base_path = p[:-len("/p.js")]
                    KasadaSolver._base_cache = self.base_path
                    return self.base_path
        except Exception:
            pass
        KasadaSolver._base_cache = self.base_path
        return self.base_path

    async def init(self):
        if not await self._do_tl():
            return False
        await self._do_mfc()
        return bool(self.ct)

    async def _do_tl(self):
        url = f"{self.base_url}{self.base_path}/tl"
        body = encode_payload(build_fingerprint(self.user_agent))
        try:
            r = await self.session.post(url, data=body, timeout=12, headers={
                "Content-Type": "text/plain",
                "x-kpsdk-v": self.version,
                "Origin": self.site,
                "Referer": self.site + "/",
            })
            if r.status_code != 200:
                return False
            self.ct = r.headers.get("x-kpsdk-ct")
            self.st = r.headers.get("x-kpsdk-st")
            self.ct_expiry = time.time() + 1500
            return bool(self.ct)
        except Exception:
            return False

    async def _do_mfc(self):
        url = f"{self.base_url}{self.base_path}/mfc"
        try:
            r = await self.session.get(url, timeout=12, headers={
                "x-kpsdk-v": self.version,
                "x-kpsdk-h": "01",
                "x-kpsdk-ct": self.ct or "",
                "Origin": self.site,
                "Referer": self.site + "/",
            })
            if r.status_code == 200:
                self.h = r.headers.get("x-kpsdk-h")
                self.fc = r.headers.get("x-kpsdk-fc")
                return True
        except Exception:
            pass
        return False

    def is_valid(self):
        return bool(self.ct) and time.time() < self.ct_expiry

    def kasada_headers(self, cd=None):
        if not self.is_valid():
            raise RuntimeError("session expired")
        if cd is None:
            cd = json.dumps(solve_pow(), separators=(",", ":"))
        hdrs = {
            "x-kpsdk-ct": self.ct,
            "x-kpsdk-cd": cd,
            "x-kpsdk-v": self.version,
            "x-kpsdk-h": self.h or "01",
        }
        if self.fc:
            hdrs["x-kpsdk-fc"] = self.fc
        return hdrs

    async def close(self):
        try:
            if self.session is None:
                return
            if hasattr(self.session, "close"):
                res = self.session.close()
                if asyncio.iscoroutine(res):
                    await res
        except Exception:
            pass


class TempMailTM:
    url = "https://temp-mail.app/api/mail"

    def __init__(self, proxy=None):
        self.v = str(uuid.uuid4())
        self.s = requests.Session()
        if proxy:
            self.s.proxies = {"http": proxy, "https": proxy}
        self.h = {
            "Host": "temp-mail.app",
            "Connection": "keep-alive",
            "sec-ch-ua-platform": '"Windows"',
            "User-Agent": UA_CHROME,
            "visitor-id": self.v,
            "Accept": "*/*",
            "Referer": "https://temp-mail.app/",
            "Accept-Language": "en-US,en;q=0.9",
        }
        self.mail = None

    def gen(self, rts=3):
        for a in range(1, rts + 1):
            try:
                r = self.s.get(
                    f"{self.url}/address", headers=self.h,
                    params={"refresh": "true", "expire": "1440", "part": "main"}, timeout=10
                )
                if r.status_code != 200 or not r.text.strip():
                    if a < rts:
                        time.sleep(0.5)
                        continue
                    return None
                d = r.json()
            except Exception:
                if a < rts:
                    time.sleep(0.5)
                    continue
                return None
            self.mail = d.get("address") or d.get("email")
            if not self.mail:
                self.mail = d if isinstance(d, str) else None
            return self.mail
        return None

    def fetch(self):
        try:
            r = self.s.get(f"{self.url}/list", headers=self.h, params={"part": "main"}, timeout=10)
            d = r.json()
            if isinstance(d, dict) and "message" in d:
                return d["message"]
            return d
        except Exception:
            return []

    def get(self, to=90, pi=2):
        if not self.mail:
            return None
        st = time.time()
        while time.time() - st < to:
            ibx = self.fetch()
            if isinstance(ibx, list):
                for m in ibx:
                    sub = (m.get("subject") or "").lower()
                    snd = (m.get("from") or m.get("sender") or "").lower()
                    if "kick" not in sub and "kick" not in snd:
                        continue
                    bd = (m.get("body") or m.get("text") or m.get("html") or "")
                    c_ = None
                    mtc = re.search(r"\b(\d{6})\b", sub)
                    if mtc:
                        c_ = mtc.group(1)
                    if not c_:
                        for pat in (r"(?:code|verify|verification)[:\s]*(\d{4,8})", r"\b(\d{6})\b", r"\b(\d{4,8})\b"):
                            mtc = re.search(pat, bd, re.IGNORECASE)
                            if mtc:
                                c_ = mtc.group(1)
                                break
                    if c_:
                        return c_
            time.sleep(pi)
        return None


class TempMailEN:
    API = "https://www.emailnator.com"

    def __init__(self, proxy=None):
        self.s = requests.Session()
        if proxy:
            self.s.proxies = {"http": proxy, "https": proxy}
        self.s.headers.update({
            "User-Agent": UA_CHROME,
            "Content-Type": "application/json",
            "Accept": "application/json",
            "Origin": self.API,
            "Referer": self.API + "/",
        })
        self.mail = None

    def gen(self, rts=3):
        for i in range(rts):
            try:
                if i == rts - 1:
                    self.s.get(self.API + "/", timeout=10)
                r = self.s.post(self.API + "/api/generate-email", json={"ids": [3]}, timeout=10)
                d = r.json()
                if d.get("status") == "success" and d.get("email"):
                    self.mail = d["email"]
                    return self.mail
            except Exception:
                time.sleep(0.5)
        return None

    def fetch(self):
        try:
            r = self.s.post(self.API + "/api/message-list", json={"email": self.mail, "limit": 20}, timeout=10)
            return r.json().get("messages", [])
        except Exception:
            return []

    def get(self, to=90, pi=2):
        if not self.mail:
            return None
        since = time.time() - 60
        seen = set()
        st = time.time()
        while time.time() - st < to:
            for m in self.fetch():
                mid = m.get("id")
                if not mid or mid in seen or (m.get("timestamp") or 0) < since:
                    continue
                seen.add(mid)
                blob = (str(m.get("from") or "") + " " + str(m.get("subject") or "")).lower()
                if "kick" not in blob:
                    continue
                try:
                    full = self.s.get(self.API + "/api/message/" + mid, timeout=10).json()
                except Exception:
                    continue
                mtc = re.search(r"\b(\d{6})\b", json.dumps(full))
                if mtc:
                    return mtc.group(1)
            time.sleep(pi)
        return None


class TempMailTMP:
    API = "https://tempmail.plus/api"
    DOMAINS = ["fexpost.com", "fexbox.org", "fextemp.com", "any.pink", "merepost.com"]

    def __init__(self, proxy=None):
        self.s = requests.Session()
        if proxy:
            self.s.proxies = {"http": proxy, "https": proxy}
        self.s.headers.update({"User-Agent": UA_CHROME, "Accept": "application/json"})
        self.mail = None

    def gen(self, rts=3):
        for _ in range(rts):
            try:
                name = "".join(random.choices(string.ascii_lowercase + string.digits, k=12))
                self.mail = f"{name}@{random.choice(self.DOMAINS)}"
                return self.mail
            except Exception:
                time.sleep(0.3)
        return None

    def fetch(self):
        try:
            r = self.s.get(self.API + "/mails", params={"email": self.mail, "limit": 20}, timeout=10)
            return r.json().get("mail_list", [])
        except Exception:
            return []

    def get(self, to=90, pi=1):
        if not self.mail:
            return None
        seen = set()
        st = time.time()
        while time.time() - st < to:
            for m in self.fetch():
                mid = m.get("mail_id") or m.get("id")
                if not mid or mid in seen:
                    continue
                seen.add(mid)
                blob = " ".join(str(m.get(k) or "") for k in ("mail_from", "from_mail", "from_name", "mail_subject", "subject", "mail_excerpt")).lower()
                if "kick" not in blob:
                    continue
                text = blob
                try:
                    full = self.s.get(f"{self.API}/mails/{mid}", params={"email": self.mail}, timeout=10).json()
                    text += " " + " ".join(str(full.get(k) or "") for k in ("mail_subject", "mail_text", "mail_html", "mail_excerpt"))
                except Exception:
                    pass
                mtc = re.search(r"\b(\d{6})\b", text)
                if mtc:
                    return mtc.group(1)
            time.sleep(pi)
        return None


class TempMailMTM:
    API = "https://api.mail.tm"

    def __init__(self, proxy=None):
        self.mail = None
        self.pw = None
        self.token = None
        self.proxy = proxy

    def _req(self, method, path, **kw):
        kw.setdefault("proxies", {"http": self.proxy, "https": self.proxy} if self.proxy else None)
        return requests.request(method, self.API + path, timeout=10, **kw)

    def gen(self, rts=3):
        dom = None
        for _ in range(rts):
            try:
                d = self._req("GET", "/domains").json()
                dom = d["hydra:member"][0]["domain"]
                break
            except Exception:
                time.sleep(0.5)
        if not dom:
            return None
        user = "".join(random.choices(string.ascii_lowercase, k=10))
        self.mail = f"{user}@{dom}"
        self.pw = "".join(random.choices(string.ascii_letters + string.digits, k=16))
        try:
            r = self._req("POST", "/accounts", json={"address": self.mail, "password": self.pw})
            if r.status_code not in (200, 201):
                return None
            t = self._req("POST", "/token", json={"address": self.mail, "password": self.pw})
            if t.status_code != 200:
                return None
            self.token = t.json()["token"]
            return self.mail
        except Exception:
            return None

    def fetch(self):
        try:
            r = self._req("GET", "/messages", headers={"Authorization": f"Bearer {self.token}"})
            return r.json().get("hydra:member", [])
        except Exception:
            return []

    def get(self, to=90, pi=2):
        if not self.mail:
            return None
        st = time.time()
        seen = set()
        while time.time() - st < to:
            for m in self.fetch():
                mid = m.get("id")
                if not mid or mid in seen:
                    continue
                seen.add(mid)
                try:
                    full = self._req("GET", f"/messages/{mid}", headers={"Authorization": f"Bearer {self.token}"}).json()
                except Exception:
                    continue
                text = " ".join(str(full.get(k) or "") for k in ("subject", "intro", "text", "html"))
                if "kick" not in text.lower():
                    continue
                mtc = re.search(r"\b(\d{6})\b", text)
                if mtc:
                    return mtc.group(1)
            time.sleep(pi)
        return None


USERNAME_WORDS = [
    "silent", "swift", "wild", "lucky", "bright", "calm", "bold", "cool",
    "epic", "fast", "gold", "iron", "keen", "loud", "mint", "neon",
    "pure", "quick", "rare", "sharp", "sleek", "smart", "snow", "soft",
    "solar", "star", "steel", "storm", "titan", "urban", "vibe", "warm",
    "wave", "wind", "wise", "zen", "zone", "zest", "echo", "nova",
    "flux", "hero", "iris", "jade", "kite", "luna", "myth", "onyx",
]


def gen_kick_user():
    word = random.choice(USERNAME_WORDS)
    suffix = secrets.token_hex(4)
    username = (word + suffix)[:20].lower()
    if len(username) < 6:
        username = username + str(random.randint(100, 999))
    return username


def gen_kick_pass():
    chars = string.ascii_letters + string.digits + "!@#^"
    pw = [
        random.choice(string.ascii_uppercase),
        random.choice(string.ascii_lowercase),
        random.choice(string.digits),
        random.choice("!@#^"),
    ]
    pw += random.choices(chars, k=random.randint(8, 15))
    random.shuffle(pw)
    return "".join(pw)


def _username_available(username):
    if not requests:
        return None
    clean = (username or "").strip().lower()
    if not clean or len(clean) < 3 or len(clean) > 24:
        return False
    try:
        r = requests.get(
            f"https://kick.com/api/v2/channels/{clean}",
            headers={"User-Agent": UA_CHROME, "Accept": "application/json"},
            timeout=8,
        )
        if r.status_code == 404:
            return True
        if r.status_code == 200:
            return False
        if r.status_code == 429:
            return None
        return None
    except Exception:
        return None


MOBILE_HEADERS = {
    "Accept": "application/json, text/plain, */*",
    "X-App-Version": "39.7.19",
    "Content-Type": "application/json",
    "X-App-Platform": "Android",
    "Origin": "https://localhost",
    "Sec-Fetch-Site": "cross-site",
    "Sec-Fetch-Mode": "cors",
    "Sec-Fetch-Dest": "empty",
    "Referer": "https://localhost/",
    "Accept-Encoding": "gzip, deflate",
    "Accept-Language": "en-US,en;q=0.9",
    "x-requested-with": "XMLHttpRequest",
}


async def _kick_post(sess, url, hdrs, payload):
    return await sess.post(url, json=payload, headers=hdrs, timeout=10)


async def _account_gen_worker(sid, stop_event, target, threads, proxy_pool):
    update_stats(sid, views=0, fails=0, done=0, target=target)
    has_cffi = HAS_CURL_CFFI and CffiAsyncSession is not None
    push_log(sid, f"Account Generator starting — target: {target}, workers: {threads}", "info")
    if not has_cffi:
        push_log(sid, "WARNING: curl_cffi not installed — Kasada will likely fail", "err")
    if proxy_pool:
        push_log(sid, f"Using {len(proxy_pool)} proxies", "info")
    else:
        push_log(sid, "No proxies loaded — running direct", "info")

    stats = {"ok": 0, "fail": 0, "active": 0}
    lock = asyncio.Lock()
    remaining = [int(target)]
    wid_counter = [0]

    all_providers = [
        (TempMailTMP, "tempmail.plus"),
        (TempMailTM, "temp-mail.app"),
        (TempMailMTM, "mail.tm"),
        (TempMailEN, "emailnator"),
    ]

    async def pick_username(wid):
        for i in range(8):
            cand = gen_kick_user()
            avail = await asyncio.to_thread(_username_available, cand)
            if avail is True:
                push_log(sid, f"[W{wid}] ✓ Username free: {cand}", "ok")
                return cand
            if avail is None:
                push_log(sid, f"[W{wid}] ? Username check unavailable, using: {cand}", "info")
                return cand
            push_log(sid, f"[W{wid}] ✗ Username taken: {cand}", "info")
        return None

    async def reinit_kasada(ks, wid):
        proxy = random.choice(proxy_pool) if proxy_pool else None
        ks2 = KasadaSolver(proxy=proxy)
        try:
            await ks2.detect_base_path()
        except Exception:
            pass
        for attempt in range(1, 4):
            if stop_event.is_set():
                return None, None
            try:
                if await ks2.init():
                    cd_json = json.dumps(await asyncio.to_thread(solve_pow), separators=(",", ":"))
                    kh = ks2.kasada_headers(cd_json)
                    hdrs2 = dict(MOBILE_HEADERS)
                    hdrs2["User-Agent"] = ks2.user_agent
                    hdrs2["X-Kpsdk-V"] = kh["x-kpsdk-v"]
                    hdrs2["x-kpsdk-ct"] = kh["x-kpsdk-ct"]
                    hdrs2["x-kpsdk-cd"] = kh["x-kpsdk-cd"]
                    if kh.get("x-kpsdk-h"):
                        hdrs2["x-kpsdk-h"] = kh["x-kpsdk-h"]
                    if kh.get("x-kpsdk-fc"):
                        hdrs2["x-kpsdk-fc"] = kh["x-kpsdk-fc"]
                    return ks2, hdrs2
            except Exception:
                pass
            await asyncio.sleep(1)
        return None, None

    async def generate_one(wid):
        async with lock:
            stats["active"] += 1
        ks = None
        try:
            user = await pick_username(wid)
            if not user:
                push_log(sid, f"[W{wid}] ✗ No available username after 8 tries", "err")
                async with lock:
                    stats["fail"] += 1
                update_stats(sid, fails=stats["fail"], done=stats["ok"] + stats["fail"])
                return

            proxy = random.choice(proxy_pool) if proxy_pool else None
            push_log(sid, f"[W{wid}] ▸ Kasada init (proxy: {'yes' if proxy else 'none'})", "info")

            ks = KasadaSolver(proxy=proxy)
            try:
                await ks.detect_base_path()
            except Exception:
                pass

            init_ok = False
            for attempt in range(1, 4):
                if stop_event.is_set():
                    return
                try:
                    if await ks.init():
                        init_ok = True
                        break
                    push_log(sid, f"[W{wid}] ✗ Kasada init failed ({attempt}/3)", "err")
                except Exception as e:
                    push_log(sid, f"[W{wid}] ✗ Kasada error: {type(e).__name__}", "err")
                await asyncio.sleep(1)

            if not init_ok:
                push_log(sid, f"[W{wid}] ✗ Kasada failed — abandoning account", "err")
                async with lock:
                    stats["fail"] += 1
                update_stats(sid, fails=stats["fail"], done=stats["ok"] + stats["fail"])
                return

            push_log(sid, f"[W{wid}] ✓ Kasada OK", "ok")

            push_log(sid, f"[W{wid}] ▸ Solving PoW...", "info")
            pow_start = time.time()
            try:
                cd_json = json.dumps(await asyncio.to_thread(solve_pow), separators=(",", ":"))
                pow_ms = int((time.time() - pow_start) * 1000)
                push_log(sid, f"[W{wid}] ✓ PoW solved ({pow_ms}ms)", "ok")
            except Exception as e:
                push_log(sid, f"[W{wid}] ✗ PoW failed: {str(e)[:60]}", "err")
                async with lock:
                    stats["fail"] += 1
                update_stats(sid, fails=stats["fail"], done=stats["ok"] + stats["fail"])
                return

            kh = ks.kasada_headers(cd_json)
            hdrs = dict(MOBILE_HEADERS)
            hdrs["User-Agent"] = ks.user_agent
            hdrs["X-Kpsdk-V"] = kh["x-kpsdk-v"]
            hdrs["x-kpsdk-ct"] = kh["x-kpsdk-ct"]
            hdrs["x-kpsdk-cd"] = kh["x-kpsdk-cd"]
            if kh.get("x-kpsdk-h"):
                hdrs["x-kpsdk-h"] = kh["x-kpsdk-h"]
            if kh.get("x-kpsdk-fc"):
                hdrs["x-kpsdk-fc"] = kh["x-kpsdk-fc"]

            paw = gen_kick_pass()
            token = None
            mail = None

            for mail_attempt in range(1, 7):
                if stop_event.is_set():
                    return
                push_log(sid, f"[W{wid}] ▸ Creating mailbox ({mail_attempt}/6)...", "info")
                tm = None
                tm_name = None
                shift = (mail_attempt - 1) % len(all_providers)
                providers = all_providers[shift:] + all_providers[:shift]
                for cls, name in providers:
                    try:
                        inst = cls(proxy)
                        m = await asyncio.to_thread(inst.gen)
                        if m:
                            tm = inst
                            tm_name = name
                            mail = m
                            break
                    except Exception:
                        continue
                if not mail or not tm:
                    push_log(sid, f"[W{wid}] ✗ All mail providers failed", "err")
                    continue

                push_log(sid, f"[W{wid}] ✓ Mail ({tm_name}): {mail}", "ok")

                push_log(sid, f"[W{wid}] ▸ Sending verification code...", "info")
                try:
                    ml = await _kick_post(ks.session, "https://kick.com/api/v1/signup/send/email/", hdrs, {"email": mail.strip()})
                    st = ml.status_code
                except Exception as e:
                    push_log(sid, f"[W{wid}] ✗ send/email error: {type(e).__name__}", "err")
                    continue
                if st in (429, 403):
                    push_log(sid, f"[W{wid}] ✗ Rate limited on send/email (HTTP {st}) — refreshing Kasada", "err")
                    ks_new, hdrs_new = await reinit_kasada(ks, wid)
                    if ks_new is None:
                        push_log(sid, f"[W{wid}] ✗ Could not refresh Kasada", "err")
                        continue
                    try:
                        await ks.close()
                    except Exception:
                        pass
                    ks, hdrs = ks_new, hdrs_new
                    continue
                if st != 204:
                    push_log(sid, f"[W{wid}] ✗ send/email → HTTP {st}: {(ml.text or '')[:80]}", "err")
                    continue
                push_log(sid, f"[W{wid}] ✓ Code sent", "ok")

                push_log(sid, f"[W{wid}] ▸ Waiting for mail (90s)...", "info")
                code = await asyncio.to_thread(tm.get, 90, 1)
                if not code:
                    push_log(sid, f"[W{wid}] ✗ No code received in 90s", "err")
                    continue
                push_log(sid, f"[W{wid}] ✓ Code: {code}", "ok")

                push_log(sid, f"[W{wid}] ▸ Verifying code...", "info")
                try:
                    ony = await _kick_post(ks.session, "https://kick.com/api/v1/signup/verify/code", hdrs, {"email": mail.strip(), "code": str(code).strip()})
                    if ony.status_code != 204:
                        push_log(sid, f"[W{wid}] ✗ verify/code → HTTP {ony.status_code}: {(ony.text or '')[:80]}", "err")
                        continue
                except Exception as e:
                    push_log(sid, f"[W{wid}] ✗ verify/code error: {type(e).__name__}", "err")
                    continue
                push_log(sid, f"[W{wid}] ✓ Code verified", "ok")

                reg_attempt = 0
                while reg_attempt < 3 and not token:
                    if stop_event.is_set():
                        return
                    reg_attempt += 1
                    push_log(sid, f"[W{wid}] ▸ Registering ({user}) attempt {reg_attempt}/3...", "info")
                    jsn = {
                        "agreed_to_terms": True,
                        "isMobileRequest": True,
                        "birthdate": "04/04/2000",
                        "email": mail.strip(),
                        "cf_captcha_token": "",
                        "password": paw,
                        "password_confirmation": paw,
                        "username": user,
                    }
                    try:
                        r = await _kick_post(ks.session, "https://kick.com/register", hdrs, jsn)
                        if r.status_code == 200:
                            try:
                                token = json.loads(r.text).get("token")
                            except Exception:
                                token = None
                            if token:
                                push_log(sid, f"[W{wid}] ✓ Account created: {user}", "ok")
                                break
                            else:
                                push_log(sid, f"[W{wid}] ✗ Register 200 but no token", "err")
                                break
                        body_lower = (r.text or "").lower()
                        if r.status_code == 422 and "email" in body_lower and "taken" in body_lower:
                            push_log(sid, f"[W{wid}] ✗ Email already taken — trying new mailbox", "err")
                            break
                        if reg_attempt < 3 and "username" in body_lower and any(w in body_lower for w in ("taken", "exists", "already", "in use", "unavailable")):
                            push_log(sid, f"[W{wid}] ✗ Username '{user}' rejected as taken", "err")
                            new_user = await pick_username(wid)
                            if not new_user:
                                push_log(sid, f"[W{wid}] ✗ No replacement username", "err")
                                break
                            user = new_user
                            continue
                        push_log(sid, f"[W{wid}] ✗ Register → HTTP {r.status_code}: {(r.text or '')[:100]}", "err")
                        break
                    except Exception as e:
                        push_log(sid, f"[W{wid}] ✗ Register error: {type(e).__name__}: {str(e)[:80]}", "err")
                        break

                if token:
                    break

            if token:
                try:
                    with open(TOKENS_FILE, "a", encoding="utf-8") as f:
                        f.write(json.dumps({"token": token, "mail": mail.strip(), "password": paw, "username": user}) + "\n")
                except Exception as e:
                    push_log(sid, f"[W{wid}] ✗ Failed to save token: {e}", "err")
                async with lock:
                    stats["ok"] += 1
                    ok_n = stats["ok"]
                update_stats(sid, views=ok_n, done=stats["ok"] + stats["fail"], tokens=_count_tokens())
                push_log(sid, f"[W{wid}] ★ Saved to tokens.txt ({_count_tokens()} total)", "ok")
            else:
                async with lock:
                    stats["fail"] += 1
                update_stats(sid, fails=stats["fail"], done=stats["ok"] + stats["fail"])
                push_log(sid, f"[W{wid}] ✗ Account gen failed", "err")
        except Exception as e:
            push_log(sid, f"[W{wid}] ✗ Flow exception: {type(e).__name__}: {str(e)[:80]}", "err")
            async with lock:
                stats["fail"] += 1
            update_stats(sid, fails=stats["fail"], done=stats["ok"] + stats["fail"])
        finally:
            try:
                if ks is not None:
                    await ks.close()
            except Exception:
                pass
            async with lock:
                stats["active"] = max(0, stats["active"] - 1)

    async def worker():
        async with lock:
            wid = wid_counter[0]
            wid_counter[0] += 1
        while not stop_event.is_set():
            async with lock:
                if remaining[0] <= 0:
                    return
                remaining[0] -= 1
            await generate_one(wid)

    n_workers = max(1, min(int(threads), int(target)))
    push_log(sid, f"Launching {n_workers} workers for {target} accounts", "info")
    try:
        await asyncio.gather(*[worker() for _ in range(n_workers)], return_exceptions=True)
    except Exception as e:
        push_log(sid, f"Gather error: {str(e)[:80]}", "err")

    push_log(sid, f"Generator done: {stats['ok']} created, {stats['fail']} failed", "ok")
    update_stats(sid, views=stats["ok"], fails=stats["fail"], done=stats["ok"] + stats["fail"])

CHANGELOG = [
    {
        "version": "1.0.0",
        "date": "2026-04-01",
        "tag": "Release",
        "notes": [
            "Kick Follow Bot with endpoint fallback",
            "Kick Chat Spam with per-token cooldowns",
            "Kick Account Generator with username checker",
            "Hardcoded auth — key bound to HWID",
            "HWID reset from login screen",
            "Cross-platform HWID (macOS + Windows stable)",
            "Login input fixed on macOS",
        ],
    },
]


class AethyxAPI:
    def __init__(self, auth):
        self.auth = auth
        self.window = None

    def set_window(self, w):
        self.window = w

    def get_app_info(self):
        return {"name": APP_NAME, "version": APP_VERSION, "data_dir": BASE}

    def get_hwid(self):
        return format_hwid(self.auth.hwid)

    def check_auth_local(self):
        return self.auth.status()

    def revalidate(self):
        ok, reason = self.auth.validate()
        st = self.auth.status()
        st["reason"] = reason
        return st

    def login(self, key):
        ok, msg = self.auth.login(key)
        if not ok:
            return {"ok": False, "error": msg}
        return {"ok": True, "user": self.auth.user, "expires_at": self.auth.expires_at}

    def reset_hwid(self, key):
        ok, msg = self.auth.reset_hwid(key)
        if not ok:
            return {"ok": False, "error": msg}
        return {"ok": True, "note": msg}

    def logout(self):
        self.auth.logout()
        return True

    def poll_logs(self, sid):
        return poll_logs(sid)

    def poll_status(self, sid):
        return poll_status(sid)

    def poll_stats(self, sid):
        return poll_stats(sid)

    def get_changelog(self):
        return CHANGELOG

    def lookup_channel(self, sid, username):
        ok, reason = self.auth.validate()
        if not ok:
            return {"ok": False, "error": "not_authenticated", "reason": reason}
        clean = (username or "").strip().lower().lstrip("@")
        if not clean:
            return {"ok": False, "error": "empty_channel"}
        info = kick_lookup_channel(clean)
        if not info:
            update_stats(sid, channel=clean, channel_status="Not found")
            push_log(sid, f"Channel lookup failed: {clean}", "err")
            return {"ok": False, "error": "not_found"}
        update_stats(sid, channel=info["slug"], channel_status="Live" if info["is_live"] else "Offline")
        push_log(sid, f"✓ {info['slug']} — ID {info['id']} — {'LIVE' if info['is_live'] else 'offline'}", "ok")
        return {"ok": True, "channel": info}

    def start_service(self, sid, service, params):
        ok, reason = self.auth.validate()
        if not ok:
            return {"ok": False, "error": "not_authenticated", "reason": reason}
        params = params or {}
        if not acquire_job(sid):
            push_log(sid, "Another job is running", "err")
            return {"ok": False, "error": "busy"}
        stop = user_stop(sid)
        update_stats(sid, views=0, fails=0, done=0, target=0)

        def run():
            try:
                if service == "followers":
                    username = str(params.get("channel", "")).strip()
                    if not username:
                        push_log(sid, "No channel specified", "err")
                        return
                    amount = max(1, min(10000, int(params.get("amount", 50) or 50)))
                    threads = max(1, min(100, int(params.get("threads", 5) or 5)))
                    use_proxy = bool(params.get("use_proxy", True))
                    set_status(sid, f"Following {username} — {amount} target", service)
                    _follow_job(sid, username, amount, threads, stop, use_proxy)
                elif service == "chatters":
                    username = str(params.get("channel", "")).strip()
                    if not username:
                        push_log(sid, "No channel specified", "err")
                        return
                    msg_text = str(params.get("message", "")).strip()
                    messages = [m.strip() for m in msg_text.splitlines() if m.strip()] or ["hello"]
                    amount = max(1, min(10000, int(params.get("amount", 50) or 50)))
                    threads = max(1, min(100, int(params.get("threads", 10) or 10)))
                    use_proxy = bool(params.get("use_proxy", True))
                    set_status(sid, f"Chatting on {username} — {amount} messages", service)
                    _chat_job(sid, username, messages, amount, threads, stop, use_proxy)
                elif service == "account_gen":
                    amount = max(1, min(10000, int(params.get("amount", 5) or 5)))
                    threads = max(1, min(10, int(params.get("threads", 2) or 2)))
                    use_proxy = bool(params.get("use_proxy", True))
                    proxy_pool = load_proxy_pool() if use_proxy else []
                    set_status(sid, f"Generating {amount} accounts ({threads} workers)", service)
                    push_log(sid, f"=== Account Generator: {amount} accounts, {threads} workers ===", "info")
                    asyncio.run(_account_gen_worker(sid, stop, amount, threads, proxy_pool))
                else:
                    push_log(sid, f"Unknown service: {service}", "err")
            except Exception as e:
                push_log(sid, f"Service error: {type(e).__name__}: {str(e)[:100]}", "err")
            finally:
                set_status(sid, "", "")
                release_job(sid)

        threading.Thread(target=run, daemon=True).start()
        return {"ok": True}

    def stop_all(self, sid):
        get_session(sid)["stop"].set()
        set_status(sid, "", "")
        push_log(sid, "■ STOP requested", "info")
        return True


HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>AETHYX AIO</title>
<style>
:root {
  --bg: #0a0b10;
  --bg-2: #0e0f16;
  --bg-3: #14151d;
  --bg-4: #1a1b24;
  --border: #1e1f2a;
  --border-2: #262731;
  --text: #ececf4;
  --text-2: #8a8c9a;
  --text-3: #565865;
  --accent: #7c3aed;
  --accent-2: #a78bfa;
  --accent-glow: rgba(124, 58, 237, 0.4);
  --accent-bg: rgba(124, 58, 237, 0.12);
  --success: #4ade80;
  --success-bg: rgba(74, 222, 128, 0.12);
  --danger: #f87171;
  --danger-bg: rgba(248, 113, 113, 0.12);
  --warning: #fbbf24;
  --mono: ui-monospace, "SF Mono", Menlo, Monaco, Consolas, monospace;
  --sans: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
}
* { box-sizing: border-box; margin: 0; padding: 0; }
body {
  height: 100vh;
  font-family: var(--sans);
  background: var(--bg);
  color: var(--text);
  font-size: 13px;
  overflow: hidden;
  -webkit-user-select: none;
  user-select: none;
}
input, textarea, .log-body {
  -webkit-user-select: text !important;
  user-select: text !important;
  -webkit-user-modify: read-write !important;
}
input, textarea {
  -webkit-appearance: none;
  appearance: none;
  font-family: inherit;
}
::-webkit-scrollbar { width: 6px; height: 6px; }
::-webkit-scrollbar-track { background: transparent; }
::-webkit-scrollbar-thumb { background: #262731; border-radius: 3px; }
::-webkit-scrollbar-thumb:hover { background: #353644; }
.hidden { display: none !important; }
button { font-family: inherit; }

.login-wrap {
  position: fixed;
  inset: 0;
  display: flex;
  align-items: center;
  justify-content: center;
  background: var(--bg);
  background-image:
    radial-gradient(circle at 30% 20%, rgba(124, 58, 237, 0.15), transparent 50%),
    radial-gradient(circle at 70% 80%, rgba(124, 58, 237, 0.08), transparent 50%);
  z-index: 200;
}
.login-card {
  width: 400px;
  background: var(--bg-3);
  border: 1px solid var(--border);
  border-radius: 16px;
  padding: 40px 36px 28px;
  text-align: center;
  box-shadow: 0 30px 90px rgba(0, 0, 0, 0.6), 0 0 60px rgba(124, 58, 237, 0.1);
  position: relative;
}
.login-card::before {
  content: '';
  position: absolute;
  top: -1px;
  left: 20%;
  right: 20%;
  height: 1px;
  background: linear-gradient(90deg, transparent, var(--accent-2), transparent);
}
.login-logo {
  width: 64px;
  height: 64px;
  margin: 0 auto 18px;
  border-radius: 16px;
  background: linear-gradient(135deg, var(--accent-2), var(--accent));
  display: flex;
  align-items: center;
  justify-content: center;
  font-weight: 900;
  font-size: 28px;
  color: #fff;
  box-shadow: 0 0 40px var(--accent-glow);
  letter-spacing: -1px;
}
.login-title {
  font-size: 22px;
  font-weight: 800;
  letter-spacing: 4px;
  margin-bottom: 6px;
}
.login-ver {
  font-size: 10px;
  color: var(--text-2);
  letter-spacing: 2px;
  text-transform: uppercase;
  margin-bottom: 28px;
  font-family: var(--mono);
}
.login-key {
  width: 100%;
  background: var(--bg);
  border: 1px solid var(--border-2);
  border-radius: 10px;
  padding: 14px 16px;
  color: var(--text);
  font-size: 13px;
  font-family: var(--mono);
  outline: none;
  text-align: center;
  letter-spacing: 1.5px;
  margin-bottom: 12px;
  transition: border-color 0.15s;
  -webkit-user-select: text !important;
  user-select: text !important;
}
.login-key:focus {
  border-color: var(--accent);
  box-shadow: 0 0 0 3px var(--accent-bg);
}
.login-key::placeholder { color: var(--text-3); letter-spacing: 1px; }
.login-err {
  background: var(--danger-bg);
  border: 1px solid rgba(248, 113, 113, 0.3);
  color: var(--danger);
  border-radius: 8px;
  padding: 10px 12px;
  font-size: 11px;
  margin-bottom: 12px;
  display: none;
  text-align: left;
}
.login-err.show { display: block; }
.login-btn {
  width: 100%;
  background: linear-gradient(135deg, var(--accent-2), var(--accent));
  border: none;
  border-radius: 10px;
  padding: 14px;
  color: #fff;
  font-weight: 700;
  font-size: 12px;
  letter-spacing: 2px;
  text-transform: uppercase;
  cursor: pointer;
  margin-bottom: 12px;
  transition: transform 0.1s, box-shadow 0.15s;
}
.login-btn:hover { box-shadow: 0 6px 20px var(--accent-glow); }
.login-btn:active { transform: scale(0.98); }
.login-btn:disabled { opacity: 0.5; cursor: wait; }
.login-reset-btn {
  width: 100%;
  background: transparent;
  border: 1px solid var(--border-2);
  border-radius: 10px;
  padding: 10px;
  color: var(--text-2);
  font-weight: 600;
  font-size: 10px;
  letter-spacing: 1.5px;
  text-transform: uppercase;
  cursor: pointer;
  margin-bottom: 18px;
  transition: all 0.15s;
}
.login-reset-btn:hover {
  border-color: var(--warning);
  color: var(--warning);
}
.login-hwid {
  font-size: 10px;
  color: var(--text-3);
  font-family: var(--mono);
  letter-spacing: 1px;
  display: flex;
  align-items: center;
  justify-content: center;
  gap: 8px;
  padding-top: 16px;
  border-top: 1px solid var(--border);
}
.login-hwid .hwid-val { color: var(--text-2); }
.login-hwid .copy-btn {
  background: transparent;
  border: none;
  color: var(--accent-2);
  cursor: pointer;
  font-size: 10px;
  font-family: var(--mono);
  letter-spacing: 1px;
  text-transform: uppercase;
}

.shell {
  display: grid;
  grid-template-columns: 220px 1fr 340px;
  height: 100vh;
}
.sidebar {
  background: var(--bg-2);
  border-right: 1px solid var(--border);
  display: flex;
  flex-direction: column;
  overflow: hidden;
}
.side-brand {
  padding: 20px 18px 16px;
  display: flex;
  align-items: center;
  gap: 10px;
  border-bottom: 1px solid var(--border);
}
.side-logo {
  width: 34px;
  height: 34px;
  border-radius: 9px;
  background: linear-gradient(135deg, var(--accent-2), var(--accent));
  display: flex;
  align-items: center;
  justify-content: center;
  font-weight: 900;
  color: #fff;
  font-size: 15px;
  box-shadow: 0 0 16px var(--accent-glow);
}
.side-brand-text { display: flex; flex-direction: column; }
.side-name { font-size: 13px; font-weight: 800; letter-spacing: 0.5px; }
.side-sub { font-size: 9px; color: var(--text-2); letter-spacing: 1.5px; font-family: var(--mono); }
.nav-section { padding: 14px 0 8px; }
.nav-label {
  padding: 6px 18px 8px;
  font-size: 9px;
  font-weight: 700;
  letter-spacing: 1.5px;
  color: var(--text-3);
  text-transform: uppercase;
}
.nav-item {
  display: flex;
  align-items: center;
  gap: 10px;
  padding: 10px 18px;
  color: var(--text-2);
  font-size: 12px;
  font-weight: 600;
  cursor: pointer;
  border-left: 2px solid transparent;
  transition: all 0.15s;
}
.nav-item:hover { color: var(--text); background: rgba(255, 255, 255, 0.02); }
.nav-item.active {
  color: var(--accent-2);
  background: linear-gradient(90deg, var(--accent-bg), transparent);
  border-left-color: var(--accent);
}
.nav-item svg {
  width: 15px;
  height: 15px;
  stroke: currentColor;
  fill: none;
  stroke-width: 1.8;
  stroke-linecap: round;
  stroke-linejoin: round;
  flex-shrink: 0;
}
.sidebar-foot {
  margin-top: auto;
  padding: 14px 18px;
  border-top: 1px solid var(--border);
  background: var(--bg);
}
.foot-label {
  font-size: 9px;
  letter-spacing: 1.5px;
  color: var(--text-3);
  font-weight: 700;
  margin-bottom: 6px;
}
.foot-row {
  display: flex;
  align-items: center;
  justify-content: space-between;
  font-size: 11px;
}
.status-text { color: var(--text-2); font-family: var(--mono); }
.status-badge {
  padding: 2px 6px;
  border-radius: 4px;
  font-size: 9px;
  font-weight: 700;
  letter-spacing: 0.5px;
  background: var(--success-bg);
  color: var(--success);
  border: 1px solid rgba(74, 222, 128, 0.3);
}
.status-badge.busy {
  background: var(--accent-bg);
  color: var(--accent-2);
  border-color: rgba(167, 139, 250, 0.3);
}

.main-area {
  display: flex;
  flex-direction: column;
  overflow: hidden;
  background: var(--bg);
}
.topbar {
  height: 54px;
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
  padding: 0 24px;
  background: var(--bg-2);
}
.topbar-title { font-size: 14px; font-weight: 700; letter-spacing: 0.3px; }
.topbar-right {
  display: flex;
  align-items: center;
  gap: 12px;
  font-size: 11px;
  color: var(--text-2);
}
.channel-chip {
  padding: 4px 10px;
  border-radius: 5px;
  background: var(--bg-3);
  border: 1px solid var(--border-2);
  font-size: 11px;
  font-family: var(--mono);
  color: var(--text-2);
}
.channel-chip.live {
  background: var(--success-bg);
  color: var(--success);
  border-color: rgba(74, 222, 128, 0.3);
}
.btn-ghost {
  background: transparent;
  border: 1px solid var(--border-2);
  color: var(--text-2);
  padding: 6px 12px;
  border-radius: 6px;
  font-size: 11px;
  font-weight: 600;
  cursor: pointer;
  transition: all 0.15s;
}
.btn-ghost:hover { border-color: var(--danger); color: var(--danger); }

.content { flex: 1; overflow-y: auto; padding: 24px; }
.tab-content { display: none; max-width: 720px; margin: 0 auto; }
.tab-content.active { display: block; }
.card {
  background: var(--bg-3);
  border: 1px solid var(--border);
  border-radius: 12px;
  padding: 24px;
}
.card-head {
  display: flex;
  justify-content: space-between;
  align-items: flex-start;
  margin-bottom: 20px;
  padding-bottom: 16px;
  border-bottom: 1px solid var(--border);
}
.card-title { font-size: 16px; font-weight: 700; margin-bottom: 4px; }
.card-sub { font-size: 11px; color: var(--text-2); line-height: 1.4; }
.card-chip {
  padding: 3px 8px;
  border-radius: 5px;
  background: var(--accent-bg);
  color: var(--accent-2);
  border: 1px solid rgba(167, 139, 250, 0.3);
  font-size: 9px;
  font-weight: 700;
  letter-spacing: 1px;
  flex-shrink: 0;
}
.field { margin-bottom: 16px; }
.field label {
  display: block;
  font-size: 10px;
  font-weight: 700;
  color: var(--text-2);
  letter-spacing: 1px;
  text-transform: uppercase;
  margin-bottom: 6px;
}
.input {
  width: 100%;
  background: var(--bg);
  border: 1px solid var(--border-2);
  border-radius: 8px;
  padding: 10px 12px;
  color: var(--text);
  font-size: 13px;
  font-family: var(--sans);
  outline: none;
  transition: border-color 0.15s, box-shadow 0.15s;
  -webkit-user-select: text !important;
  user-select: text !important;
}
.input:focus {
  border-color: var(--accent);
  box-shadow: 0 0 0 3px var(--accent-bg);
}
.input::placeholder { color: var(--text-3); }
.input.mono { font-family: var(--mono); }
.textarea {
  width: 100%;
  min-height: 90px;
  background: var(--bg);
  border: 1px solid var(--border-2);
  border-radius: 8px;
  padding: 10px 12px;
  color: var(--text);
  font-size: 13px;
  font-family: var(--sans);
  outline: none;
  resize: vertical;
  transition: border-color 0.15s, box-shadow 0.15s;
  -webkit-user-select: text !important;
  user-select: text !important;
}
.textarea:focus {
  border-color: var(--accent);
  box-shadow: 0 0 0 3px var(--accent-bg);
}
.textarea::placeholder { color: var(--text-3); }
.input-row { display: flex; gap: 8px; }
.input-row .input { flex: 1; }
.btn-icon {
  width: 40px;
  background: var(--bg);
  border: 1px solid var(--border-2);
  border-radius: 8px;
  color: var(--text-2);
  cursor: pointer;
  font-size: 14px;
  transition: all 0.15s;
}
.btn-icon:hover { border-color: var(--accent); color: var(--accent-2); }
.field-row { display: grid; grid-template-columns: 1fr 1fr; gap: 12px; }
.stat-row {
  display: grid;
  grid-template-columns: repeat(3, 1fr);
  gap: 10px;
  margin: 16px 0;
}
.stat {
  background: var(--bg);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 12px;
}
.stat-k {
  font-size: 9px;
  letter-spacing: 1px;
  color: var(--text-2);
  font-weight: 700;
  text-transform: uppercase;
  margin-bottom: 6px;
}
.stat-v { font-size: 15px; font-weight: 700; font-family: var(--mono); color: var(--text); }
.stat-v.ok { color: var(--success); }
.stat-v.err { color: var(--danger); }
.stat-v.dim { color: var(--text-2); }
.btn-row { display: flex; gap: 10px; margin-top: 8px; }
.btn-primary {
  flex: 1;
  background: linear-gradient(135deg, var(--accent-2), var(--accent));
  border: none;
  border-radius: 8px;
  padding: 12px;
  color: #fff;
  font-weight: 700;
  font-size: 12px;
  letter-spacing: 0.5px;
  cursor: pointer;
  transition: transform 0.1s, box-shadow 0.15s;
}
.btn-primary:hover { box-shadow: 0 6px 20px var(--accent-glow); }
.btn-primary:active { transform: scale(0.98); }
.btn-primary:disabled { opacity: 0.5; cursor: not-allowed; }
.btn-secondary {
  flex: 1;
  background: var(--bg-4);
  border: 1px solid var(--border-2);
  border-radius: 8px;
  padding: 12px;
  color: var(--text-2);
  font-weight: 700;
  font-size: 12px;
  letter-spacing: 0.5px;
  cursor: pointer;
  transition: all 0.15s;
}
.btn-secondary:hover { color: var(--danger); border-color: var(--danger); }
.info-banner {
  background: var(--accent-bg);
  border: 1px solid rgba(167, 139, 250, 0.2);
  border-radius: 8px;
  padding: 12px 14px;
  font-size: 11px;
  color: var(--text-2);
  line-height: 1.5;
  margin-bottom: 16px;
}
.info-banner strong { color: var(--accent-2); }
.progress-wrap {
  background: var(--bg);
  border: 1px solid var(--border);
  border-radius: 8px;
  padding: 4px;
  margin: 12px 0;
  height: 10px;
  overflow: hidden;
}
.progress-bar {
  height: 100%;
  background: linear-gradient(90deg, var(--accent-2), var(--accent));
  border-radius: 4px;
  width: 0%;
  transition: width 0.3s;
  box-shadow: 0 0 10px var(--accent-glow);
}
.info-row {
  display: flex;
  justify-content: space-between;
  padding: 10px 0;
  border-bottom: 1px solid var(--border);
  font-size: 12px;
}
.info-row:last-child { border-bottom: none; }
.info-row .k { color: var(--text-2); }
.info-row .v { color: var(--text); font-family: var(--mono); -webkit-user-select: text !important; user-select: text !important; }
.update-card {
  background: var(--bg-3);
  border: 1px solid var(--border);
  border-radius: 10px;
  padding: 16px 18px;
  margin-bottom: 12px;
}
.update-card h4 {
  font-size: 13px;
  margin-bottom: 8px;
  color: var(--accent-2);
  font-family: var(--mono);
}
.update-card ul { list-style: none; }
.update-card li {
  font-size: 12px;
  color: var(--text-2);
  padding: 4px 0 4px 16px;
  position: relative;
  line-height: 1.5;
}
.update-card li::before {
  content: '▸';
  position: absolute;
  left: 2px;
  color: var(--accent-2);
}

.log-panel {
  background: var(--bg-2);
  border-left: 1px solid var(--border);
  display: flex;
  flex-direction: column;
  overflow: hidden;
}
.log-header {
  padding: 16px 18px;
  border-bottom: 1px solid var(--border);
  display: flex;
  align-items: center;
  justify-content: space-between;
}
.log-title {
  font-size: 12px;
  font-weight: 700;
  letter-spacing: 1px;
  text-transform: uppercase;
  color: var(--text-2);
}
.log-clear {
  background: transparent;
  border: 1px solid var(--border-2);
  color: var(--text-2);
  padding: 4px 8px;
  border-radius: 5px;
  font-size: 10px;
  font-weight: 600;
  cursor: pointer;
  letter-spacing: 0.5px;
  transition: all 0.15s;
}
.log-clear:hover { border-color: var(--accent); color: var(--accent-2); }
.log-body {
  flex: 1;
  overflow-y: auto;
  padding: 12px;
  font-family: var(--mono);
  font-size: 11px;
  line-height: 1.6;
  background: var(--bg);
  -webkit-user-select: text !important;
  user-select: text !important;
}
.log-empty {
  color: var(--text-3);
  text-align: center;
  padding: 30px 12px;
  font-style: italic;
}
.log-entry {
  padding: 4px 6px;
  border-radius: 4px;
  margin-bottom: 2px;
  word-break: break-word;
  display: flex;
  gap: 8px;
}
.log-time { color: var(--text-3); flex-shrink: 0; font-size: 10px; }
.log-msg { color: var(--text-2); flex: 1; }
.log-entry.log-ok .log-msg { color: var(--success); }
.log-entry.log-err .log-msg { color: var(--danger); }
.log-entry.log-chat .log-msg { color: var(--text); }
.log-entry.log-info .log-msg { color: var(--text-2); }
</style>
</head>
<body>

<div id="login-screen" class="login-wrap">
  <div class="login-card">
    <div class="login-logo">Æ</div>
    <div class="login-title">AETHYX AIO</div>
    <div class="login-ver">v1.0.0 · LICENSE REQUIRED</div>
    <input id="login-key" class="login-key" placeholder="AETHYX-XXXX-XXXX-XXXX-XXXX" autocomplete="off" spellcheck="false" autocorrect="off" maxlength="128" autofocus>
    <div id="login-err" class="login-err"></div>
    <button id="login-btn" class="login-btn" type="button">Unlock</button>
    <button id="reset-hwid-btn" class="login-reset-btn" type="button">Reset HWID · Moving to a new device?</button>
    <div class="login-hwid">
      HWID <span class="hwid-val" id="login-hwid-val">—</span>
      <button class="copy-btn" id="copy-hwid-btn" type="button">Copy</button>
    </div>
  </div>
</div>

<div id="app-shell" class="shell hidden">

  <aside class="sidebar">
    <div class="side-brand">
      <div class="side-logo">Æ</div>
      <div class="side-brand-text">
        <div class="side-name">AETHYX</div>
        <div class="side-sub">AIO · v1.0.0</div>
      </div>
    </div>

    <div class="nav-section">
      <div class="nav-label">Services</div>
      <div class="nav-item active" data-tab="follow">
        <svg viewBox="0 0 24 24"><path d="M16 21v-2a4 4 0 0 0-4-4H6a4 4 0 0 0-4 4v2"/><circle cx="9" cy="7" r="4"/><path d="M22 21v-2a4 4 0 0 0-3-3.87"/><path d="M16 3.13a4 4 0 0 1 0 7.75"/></svg>
        Kick Follow Bot
      </div>
      <div class="nav-item" data-tab="chat">
        <svg viewBox="0 0 24 24"><path d="M21 15a2 2 0 0 1-2 2H7l-4 4V5a2 2 0 0 1 2-2h14a2 2 0 0 1 2 2z"/></svg>
        Chat Spam
      </div>
      <div class="nav-item" data-tab="gen">
        <svg viewBox="0 0 24 24"><path d="M16 21v-2a4 4 0 0 0-4-4H5a4 4 0 0 0-4 4v2"/><circle cx="8.5" cy="7" r="4"/><line x1="20" y1="8" x2="20" y2="14"/><line x1="23" y1="11" x2="17" y2="11"/></svg>
        Account Generator
      </div>
    </div>

    <div class="nav-section">
      <div class="nav-label">System</div>
      <div class="nav-item" data-tab="settings">
        <svg viewBox="0 0 24 24"><circle cx="12" cy="12" r="3"/><path d="M19.4 15a1.65 1.65 0 0 0 .33 1.82l.06.06a2 2 0 0 1-2.83 2.83l-.06-.06a1.65 1.65 0 0 0-1.82-.33 1.65 1.65 0 0 0-1 1.51V21a2 2 0 0 1-4 0v-.09A1.65 1.65 0 0 0 9 19.4a1.65 1.65 0 0 0-1.82.33l-.06.06a2 2 0 0 1-2.83-2.83l.06-.06a1.65 1.65 0 0 0 .33-1.82 1.65 1.65 0 0 0-1.51-1H3a2 2 0 0 1 0-4h.09A1.65 1.65 0 0 0 4.6 9a1.65 1.65 0 0 0-.33-1.82l-.06-.06a2 2 0 0 1 2.83-2.83l.06.06a1.65 1.65 0 0 0 1.82.33H9a1.65 1.65 0 0 0 1-1.51V3a2 2 0 0 1 4 0v.09a1.65 1.65 0 0 0 1 1.51 1.65 1.65 0 0 0 1.82-.33l.06-.06a2 2 0 0 1 2.83 2.83l-.06.06a1.65 1.65 0 0 0-.33 1.82V9a1.65 1.65 0 0 0 1.51 1H21a2 2 0 0 1 0 4h-.09a1.65 1.65 0 0 0-1.51 1z"/></svg>
        Settings
      </div>
      <div class="nav-item" data-tab="updates">
        <svg viewBox="0 0 24 24"><path d="M21 12a9 9 0 1 1-3-6.7"/><polyline points="21 3 21 9 15 9"/></svg>
        Updates
      </div>
    </div>

    <div class="sidebar-foot">
      <div class="foot-label">SESSION</div>
      <div class="foot-row">
        <span class="status-text" id="session-status">Idle</span>
        <span class="status-badge" id="session-badge">READY</span>
      </div>
    </div>
  </aside>

  <main class="main-area">
    <div class="topbar">
      <div class="topbar-title" id="page-title">Kick Follow Bot</div>
      <div class="topbar-right">
        <span class="channel-chip" id="channel-chip">No channel</span>
        <button class="btn-ghost" id="logout-btn" type="button">Logout</button>
      </div>
    </div>

    <div class="content">

      <div class="tab-content active" id="tab-follow">
        <div class="card">
          <div class="card-head">
            <div>
              <div class="card-title">Kick Follow Bot</div>
              <div class="card-sub">Send follows to a Kick channel using tokens from tokens.txt</div>
            </div>
            <div class="card-chip">FOLLOW</div>
          </div>

          <div class="field">
            <label>Channel Username</label>
            <div class="input-row">
              <input class="input" id="follow-channel" placeholder="e.g. xqc" autocomplete="off">
              <button class="btn-icon" id="follow-lookup" type="button" title="Lookup channel">⟳</button>
            </div>
          </div>

          <div class="field-row">
            <div class="field">
              <label>Amount</label>
              <input class="input mono" id="follow-amount" type="number" value="50" min="1" max="10000">
            </div>
            <div class="field">
              <label>Threads</label>
              <input class="input mono" id="follow-threads" type="number" value="5" min="1" max="100">
            </div>
          </div>

          <div class="stat-row">
            <div class="stat">
              <div class="stat-k">Sent</div>
              <div class="stat-v ok" id="follow-stat-sent">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Failed</div>
              <div class="stat-v err" id="follow-stat-fail">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Status</div>
              <div class="stat-v dim" id="follow-stat-status">Idle</div>
            </div>
          </div>

          <div class="btn-row">
            <button class="btn-primary" data-start="followers" type="button">Start</button>
            <button class="btn-secondary" data-stop="1" type="button">Stop</button>
          </div>
        </div>
      </div>

      <div class="tab-content" id="tab-chat">
        <div class="card">
          <div class="card-head">
            <div>
              <div class="card-title">Chat Spam</div>
              <div class="card-sub">Send rotating chat messages using your token pool</div>
            </div>
            <div class="card-chip">CHAT</div>
          </div>

          <div class="field">
            <label>Channel Username</label>
            <div class="input-row">
              <input class="input" id="chat-channel" placeholder="e.g. xqc" autocomplete="off">
              <button class="btn-icon" id="chat-lookup" type="button" title="Lookup channel">⟳</button>
            </div>
          </div>

          <div class="field">
            <label>Messages (one per line)</label>
            <textarea class="textarea" id="chat-messages" placeholder="hello chat&#10;nice stream&#10;let's go"></textarea>
          </div>

          <div class="field-row">
            <div class="field">
              <label>Amount</label>
              <input class="input mono" id="chat-amount" type="number" value="50" min="1" max="10000">
            </div>
            <div class="field">
              <label>Threads</label>
              <input class="input mono" id="chat-threads" type="number" value="10" min="1" max="100">
            </div>
          </div>

          <div class="stat-row">
            <div class="stat">
              <div class="stat-k">Delivered</div>
              <div class="stat-v ok" id="chat-stat-sent">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Failed</div>
              <div class="stat-v err" id="chat-stat-fail">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Status</div>
              <div class="stat-v dim" id="chat-stat-status">Idle</div>
            </div>
          </div>

          <div class="btn-row">
            <button class="btn-primary" data-start="chatters" type="button">Start</button>
            <button class="btn-secondary" data-stop="1" type="button">Stop</button>
          </div>
        </div>
      </div>

      <div class="tab-content" id="tab-gen">
        <div class="card">
          <div class="card-head">
            <div>
              <div class="card-title">Kick Account Generator</div>
              <div class="card-sub">Automated signup with Kasada solver and temp mail → tokens.txt</div>
            </div>
            <div class="card-chip">GEN</div>
          </div>

          <div class="info-banner">
            <strong>How it works:</strong> each worker picks an available username → Kasada init → PoW → mailbox → verify code → register. Accounts are saved to <code>tokens.txt</code>. Use 2–3 workers — more risks IP rate-limiting.
          </div>

          <div class="field-row">
            <div class="field">
              <label>Target Accounts</label>
              <input class="input mono" id="gen-amount" type="number" value="5" min="1" max="10000">
            </div>
            <div class="field">
              <label>Workers</label>
              <input class="input mono" id="gen-threads" type="number" value="2" min="1" max="10">
            </div>
          </div>

          <div class="progress-wrap">
            <div class="progress-bar" id="gen-progress"></div>
          </div>
          <div style="font-size:10px; color: var(--text-2); font-family: var(--mono); text-align:center; margin-bottom:12px;" id="gen-progress-text">0 / 5 accounts</div>

          <div class="stat-row">
            <div class="stat">
              <div class="stat-k">Created</div>
              <div class="stat-v ok" id="gen-stat-ok">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Failed</div>
              <div class="stat-v err" id="gen-stat-fail">0</div>
            </div>
            <div class="stat">
              <div class="stat-k">Status</div>
              <div class="stat-v dim" id="gen-stat-status">Idle</div>
            </div>
          </div>

          <div class="btn-row">
            <button class="btn-primary" data-start="account_gen" type="button">Start</button>
            <button class="btn-secondary" data-stop="1" type="button">Stop</button>
          </div>
        </div>
      </div>

      <div class="tab-content" id="tab-settings">
        <div class="card">
          <div class="card-head">
            <div>
              <div class="card-title">Settings</div>
              <div class="card-sub">Session info and local files</div>
            </div>
            <div class="card-chip">CONFIG</div>
          </div>
          <div class="info-row"><span class="k">HWID</span><span class="v" id="settings-hwid">—</span></div>
          <div class="info-row"><span class="k">User</span><span class="v" id="settings-user">—</span></div>
          <div class="info-row"><span class="k">Expires</span><span class="v" id="settings-expires">—</span></div>
          <div class="info-row"><span class="k">Data Directory</span><span class="v" id="settings-dir">—</span></div>
          <div class="info-row"><span class="k">Tokens Loaded</span><span class="v" id="settings-tokens">0</span></div>
          <div class="info-row"><span class="k">Proxies Loaded</span><span class="v" id="settings-proxies">0</span></div>
        </div>
      </div>

      <div class="tab-content" id="tab-updates">
        <div id="updates-list"></div>
      </div>

    </div>
  </main>

  <aside class="log-panel">
    <div class="log-header">
      <div class="log-title">Console</div>
      <button class="log-clear" id="clear-logs" type="button">Clear</button>
    </div>
    <div class="log-body" id="log-body">
      <div class="log-empty" id="log-empty">Console output will appear here.</div>
    </div>
  </aside>

</div>

<script>
const SID = "main";
const $ = id => document.getElementById(id);
let REVALIDATE_TIMER = null;
let CURRENT_TAB = "follow";

const TAB_TITLES = {
  follow: "Kick Follow Bot",
  chat: "Chat Spam",
  gen: "Account Generator",
  settings: "Settings",
  updates: "Updates",
};

function focusKey() {
  try {
    const el = $("login-key");
    if (el) {
      el.focus();
      el.select();
    }
  } catch (e) {}
}

function showLogin(msg) {
  $("login-screen").classList.remove("hidden");
  $("app-shell").classList.add("hidden");
  if (msg) {
    $("login-err").textContent = msg;
    $("login-err").classList.add("show");
  } else {
    $("login-err").classList.remove("show");
  }
  setTimeout(focusKey, 50);
}

function hideLogin() {
  $("login-screen").classList.add("hidden");
  $("app-shell").classList.remove("hidden");
}

function mapError(code) {
  const map = {
    invalid_key: "Invalid license key",
    hwid_locked: "This key is bound to another device — use Reset HWID",
    revoked: "License has been revoked",
    blacklisted: "License has been revoked",
    expired: "License has expired",
    rate_limited: "Too many attempts — wait a minute",
    empty_key: "Enter a license key",
    invalid_hwid: "Hardware ID invalid",
    bad_response: "Server returned an invalid response",
    login_failed: "Login failed",
    network_error: "Cannot reach auth server",
    network_URLError: "Cannot reach auth server",
    network_TimeoutError: "Connection timed out",
    not_authenticated: "Session expired — please log in again",
    reset_failed: "HWID reset failed — check the key",
  };
  if (!code) return "Login failed";
  if (map[code]) return map[code];
  if (code.startsWith("network_")) return "Network error: " + code.slice(8);
  if (code.startsWith("http_")) return "Server error: " + code.slice(5);
  return String(code);
}

document.querySelectorAll(".nav-item").forEach(item => {
  item.addEventListener("click", () => {
    document.querySelectorAll(".nav-item").forEach(x => x.classList.remove("active"));
    document.querySelectorAll(".tab-content").forEach(x => x.classList.remove("active"));
    item.classList.add("active");
    const tab = item.dataset.tab;
    CURRENT_TAB = tab;
    $("tab-" + tab).classList.add("active");
    $("page-title").textContent = TAB_TITLES[tab] || tab;
    if (tab === "updates") loadUpdates();
  });
});

$("login-key").addEventListener("keydown", e => {
  if (e.key === "Enter") $("login-btn").click();
});

$("login-key").addEventListener("paste", e => {
  setTimeout(() => {
    const v = $("login-key").value.trim();
    if (v.length > 4) $("login-key").value = v;
  }, 10);
});

$("login-btn").addEventListener("click", async () => {
  const key = $("login-key").value.trim();
  if (!key) { showLogin("Enter a license key"); return; }
  $("login-btn").disabled = true;
  $("login-btn").textContent = "Authenticating...";
  $("login-err").classList.remove("show");
  try {
    const res = await window.pywebview.api.login(key);
    if (res.ok) {
      const st = await window.pywebview.api.check_auth_local();
      await enterApp(st);
    } else {
      showLogin(mapError(res.error));
    }
  } catch (e) {
    showLogin("Login error — try again");
  }
  $("login-btn").disabled = false;
  $("login-btn").textContent = "Unlock";
});

$("reset-hwid-btn").addEventListener("click", async () => {
  const key = $("login-key").value.trim();
  if (!key) {
    showLogin("Paste your license key first, then click Reset HWID");
    return;
  }
  const ok = confirm(
    "This will unbind your key from the old device so you can activate on this one.\n\n" +
    "You will need your license key to log back in. Continue?"
  );
  if (!ok) return;
  $("reset-hwid-btn").disabled = true;
  $("reset-hwid-btn").textContent = "Resetting...";
  try {
    const res = await window.pywebview.api.reset_hwid(key);
    if (res.ok) {
      showLogin("HWID reset — click Unlock to bind to this device");
    } else {
      showLogin(mapError(res.error));
    }
  } catch (e) {
    showLogin("Reset error — try again");
  }
  $("reset-hwid-btn").disabled = false;
  $("reset-hwid-btn").textContent = "Reset HWID · Moving to a new device?";
});

$("copy-hwid-btn").addEventListener("click", async () => {
  try {
    await navigator.clipboard.writeText($("login-hwid-val").textContent);
    $("copy-hwid-btn").textContent = "Copied";
    setTimeout(() => $("copy-hwid-btn").textContent = "Copy", 1200);
  } catch (e) {}
});

$("logout-btn").addEventListener("click", async () => {
  try { await window.pywebview.api.logout(); } catch (e) {}
  stopRevalidate();
  showLogin("");
});

function stopRevalidate() {
  if (REVALIDATE_TIMER) {
    clearInterval(REVALIDATE_TIMER);
    REVALIDATE_TIMER = null;
  }
}

function startRevalidate() {
  stopRevalidate();
  REVALIDATE_TIMER = setInterval(async () => {
    if ($("app-shell").classList.contains("hidden")) return;
    try {
      const st = await window.pywebview.api.revalidate();
      if (!st.authenticated) {
        try { await window.pywebview.api.logout(); } catch (e) {}
        stopRevalidate();
        showLogin("License revoked — please re-authenticate");
      }
    } catch (e) {}
  }, 60000);
}

async function enterApp(st) {
  hideLogin();
  try {
    const hwid = await window.pywebview.api.get_hwid();
    $("login-hwid-val").textContent = hwid;
    $("settings-hwid").textContent = hwid;
  } catch (e) {}
  try {
    const info = await window.pywebview.api.get_app_info();
    $("settings-dir").textContent = info.data_dir;
  } catch (e) {}
  if (st && st.user) {
    const uname = st.user.username || st.user.id || "user";
    $("settings-user").textContent = uname;
  }
  if (st && st.expires_at) {
    const d = new Date(st.expires_at * 1000);
    $("settings-expires").textContent = d.toLocaleString();
  }
  loadUpdates();
  startRevalidate();
}

async function loadUpdates() {
  try {
    const list = await window.pywebview.api.get_changelog();
    const el = $("updates-list");
    el.innerHTML = "";
    list.forEach(u => {
      const card = document.createElement("div");
      card.className = "update-card";
      const notes = (u.notes || []).map(n => "<li>" + n + "</li>").join("");
      card.innerHTML = "<h4>v" + u.version + " — " + u.tag + "</h4><ul>" + notes + "</ul>";
      el.appendChild(card);
    });
  } catch (e) {}
}

function appendLog(entry) {
  const body = $("log-body");
  const empty = $("log-empty");
  if (empty) empty.remove();
  const div = document.createElement("div");
  div.className = "log-entry log-" + (entry.kind || "info");
  div.innerHTML = '<span class="log-time">' + entry.ts + '</span><span class="log-msg">' + escapeHtml(entry.msg) + '</span>';
  body.appendChild(div);
  while (body.children.length > 500) body.removeChild(body.firstChild);
  body.scrollTop = body.scrollHeight;
}

function escapeHtml(s) {
  return String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
}

$("clear-logs").addEventListener("click", () => {
  $("log-body").innerHTML = '<div class="log-empty" id="log-empty">Console output will appear here.</div>';
});

async function lookupChannel(inputId) {
  const username = ($(inputId).value || "").trim();
  if (!username) return;
  const res = await window.pywebview.api.lookup_channel(SID, username);
  if (res && res.ok) {
    const ch = res.channel;
    $("channel-chip").textContent = ch.slug;
    $("channel-chip").classList.toggle("live", ch.is_live);
  }
}

$("follow-lookup").addEventListener("click", () => lookupChannel("follow-channel"));
$("chat-lookup").addEventListener("click", () => lookupChannel("chat-channel"));

function gatherParams(service) {
  if (service === "followers") {
    return {
      channel: $("follow-channel").value.trim(),
      amount: parseInt($("follow-amount").value) || 50,
      threads: parseInt($("follow-threads").value) || 5,
      use_proxy: true,
    };
  }
  if (service === "chatters") {
    return {
      channel: $("chat-channel").value.trim(),
      message: $("chat-messages").value.trim(),
      amount: parseInt($("chat-amount").value) || 50,
      threads: parseInt($("chat-threads").value) || 10,
      use_proxy: true,
    };
  }
  if (service === "account_gen") {
    return {
      amount: parseInt($("gen-amount").value) || 5,
      threads: parseInt($("gen-threads").value) || 2,
      use_proxy: true,
    };
  }
  return {};
}

document.querySelectorAll("[data-start]").forEach(btn => {
  btn.addEventListener("click", async () => {
    const service = btn.dataset.start;
    const params = gatherParams(service);
    if ((service === "followers" || service === "chatters") && !params.channel) {
      appendLog({ ts: new Date().toLocaleTimeString("en-US", { hour12: false }), msg: "Enter a channel username first", kind: "err" });
      return;
    }
    if (service === "chatters" && !params.message) {
      appendLog({ ts: new Date().toLocaleTimeString("en-US", { hour12: false }), msg: "Enter at least one message", kind: "err" });
      return;
    }
    const res = await window.pywebview.api.start_service(SID, service, params);
    if (!res.ok) {
      appendLog({ ts: new Date().toLocaleTimeString("en-US", { hour12: false }), msg: mapError(res.error), kind: "err" });
    }
  });
});

document.querySelectorAll("[data-stop]").forEach(btn => {
  btn.addEventListener("click", async () => {
    try { await window.pywebview.api.stop_all(SID); } catch (e) {}
  });
});

async function poll() {
  try {
    const st = await window.pywebview.api.poll_stats(SID);
    const status = await window.pywebview.api.poll_status(SID);
    const running = !!status.status;

    $("follow-stat-sent").textContent = st.views || 0;
    $("follow-stat-fail").textContent = st.fails || 0;
    $("follow-stat-status").textContent = running && status.service === "followers" ? "Running" : "Idle";

    $("chat-stat-sent").textContent = st.views || 0;
    $("chat-stat-fail").textContent = st.fails || 0;
    $("chat-stat-status").textContent = running && status.service === "chatters" ? "Running" : "Idle";

    $("gen-stat-ok").textContent = st.views || 0;
    $("gen-stat-fail").textContent = st.fails || 0;
    $("gen-stat-status").textContent = running && status.service === "account_gen" ? "Running" : "Idle";

    const genTarget = st.target || parseInt($("gen-amount").value) || 5;
    const genDone = (st.views || 0) + (st.fails || 0);
    const pct = genTarget > 0 ? Math.min(100, (genDone / genTarget) * 100) : 0;
    $("gen-progress").style.width = pct + "%";
    $("gen-progress-text").textContent = genDone + " / " + genTarget + " accounts";

    $("settings-tokens").textContent = st.tokens || 0;
    $("settings-proxies").textContent = st.proxies || 0;

    if (status.status) {
      $("session-status").textContent = status.status;
      $("session-badge").textContent = "RUNNING";
      $("session-badge").classList.add("busy");
    } else {
      $("session-status").textContent = "Idle";
      $("session-badge").textContent = "READY";
      $("session-badge").classList.remove("busy");
    }

    if (st.channel) {
      $("channel-chip").textContent = st.channel;
      $("channel-chip").classList.toggle("live", st.channel_status === "Live");
    }

    const logs = await window.pywebview.api.poll_logs(SID);
    if (logs && logs.length) {
      logs.forEach(appendLog);
    }
  } catch (e) {}
}
setInterval(poll, 400);

async function boot() {
  try {
    const hwid = await window.pywebview.api.get_hwid();
    $("login-hwid-val").textContent = hwid;
    $("settings-hwid").textContent = hwid;
  } catch (e) {}
  try {
    const st = await window.pywebview.api.check_auth_local();
    if (st.authenticated) {
      await enterApp(st);
      window.pywebview.api.revalidate().then(async r => {
        if (!r.authenticated) {
          try { await window.pywebview.api.logout(); } catch (e) {}
          showLogin("License no longer valid — please re-authenticate");
        }
      }).catch(() => {});
    } else {
      showLogin("");
    }
  } catch (e) {
    showLogin("");
  }
}

window.addEventListener("pywebviewready", boot);
setTimeout(focusKey, 300);
setTimeout(focusKey, 800);
</script>
</body>
</html>
"""


def main():
    hwid = get_hwid()
    auth = AuthManager(hwid)
    api = AethyxAPI(auth)

    if not HAS_WEBVIEW:
        print("pywebview not installed. Install with: pip install pywebview requests curl-cffi tls-client")
        sys.exit(1)

    window = webview.create_window(
        APP_NAME,
        html=HTML,
        js_api=api,
        width=1360,
        height=820,
        min_size=(1100, 640),
        background_color="#0a0b10",
    )
    api.set_window(window)

    def on_close():
        GLOBAL_STOP.set()

    window.events.closing += on_close
    webview.start(debug=False)


if __name__ == "__main__":
    main()