#!/usr/bin/env python3
"""Exact Zero-Float Tropical Kleene-Star, Maslov Dequantization, Critical-Edge
Threshold, and Assignment-Cycle Certificate Verifier for ARR-2026-33RNAF4XQY9CXVXA v2.

Hardened AST Zero-Float Policy:
- ZERO float literals, ZERO float()/complex() calls, ZERO true-division `/` (ast.Div),
- ZERO non-constant or negative exponents (`**` / `pow`),
- ZERO dynamic execution (`eval`, `exec`, `compile`, `__import__`, `importlib`),
- ZERO numerical float libraries (`numpy`, `scipy`, `math`, `cmath`, `decimal`, `mpmath`, `sympy`, `random`).
All arithmetic uses Python exact arbitrary-precision `int` and `fractions.Fraction`.
"""
from __future__ import annotations

import ast
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys
from typing import Any


BANNED_IMPORTS = frozenset({
    "numpy", "scipy", "math", "cmath", "decimal", "mpmath",
    "sympy", "random", "statistics", "importlib",
})
BANNED_CALLS = frozenset({
    "float", "complex", "eval", "exec", "compile", "__import__",
})
BANNED_ATTRS = frozenset({
    "__import__", "import_module",
})


def ast_audit_source(source: str, filename: str = "<string>") -> dict[str, Any]:
    """Audit Python source code for strict zero-float, zero-TrueDiv, zero-dynamic-exec discipline."""
    tree = ast.parse(source, filename=filename)
    violations: list[str] = []
    node_count = 0

    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: true division operator '/' (ast.Div) forbidden")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, ast.Div):
            violations.append(f"line {node.lineno}: augmented true division '/=' (ast.Div) forbidden")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in BANNED_IMPORTS:
                    violations.append(f"line {node.lineno}: banned import '{alias.name}'")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in BANNED_IMPORTS:
                    violations.append(f"line {node.lineno}: banned from-import '{node.module}'")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, int) and node.right.value >= 0):
                violations.append(f"line {node.lineno}: non-constant or negative '**' exponent forbidden")
        elif isinstance(node, ast.Call):
            fn = node.func
            if isinstance(fn, ast.Name):
                if fn.id in BANNED_CALLS:
                    violations.append(f"line {node.lineno}: banned call '{fn.id}()'")
                elif fn.id == "pow":
                    if len(node.args) < 2 or not (
                        isinstance(node.args[1], ast.Constant)
                        and isinstance(node.args[1].value, int)
                        and node.args[1].value >= 0
                    ):
                        violations.append(f"line {node.lineno}: non-constant or negative pow() exponent forbidden")
            elif isinstance(fn, ast.Attribute):
                if fn.attr in BANNED_ATTRS:
                    violations.append(f"line {node.lineno}: banned attribute call '.{fn.attr}()'")

    return {
        "filename": filename,
        "ast_nodes_inspected": node_count,
        "violation_count": len(violations),
        "violations": violations,
        "passed": len(violations) == 0,
    }


# ---------------------------------------------------------------------------
# Exact Rational / Tropical Algebra (ZERO floats, ZERO `/`)
# ---------------------------------------------------------------------------

TVal = Fraction | None  # None represents -infinity
TMat = list[list[TVal]]
QMat = list[list[Fraction]]


def frac(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division using Fraction(num, den) — zero ast.Div."""
    if b == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def frac_pow(x: Fraction, k: int) -> Fraction:
    """Exact rational power x^k for integer k (positive, zero, or negative)."""
    if k == 0:
        return Fraction(1, 1)
    if k < 0:
        if x == 0:
            raise ZeroDivisionError("0 to negative power")
        return frac_pow(Fraction(x.denominator, x.numerator), -k)
    res = Fraction(1, 1)
    base = x
    exp = k
    while exp > 0:
        if exp & 1:
            res = res * base
        base = base * base
        exp >>= 1
    return res


def frac_str(x: Fraction) -> str:
    if x.denominator == 1:
        return str(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def t_add(x: TVal, y: TVal) -> TVal:
    if x is None:
        return y
    if y is None:
        return x
    return x if x >= y else y


def t_mul(x: TVal, y: TVal) -> TVal:
    if x is None or y is None:
        return None
    return x + y


def t_mat_id(n: int) -> TMat:
    return [[Fraction(0, 1) if i == j else None for j in range(n)] for i in range(n)]


def t_mat_mul(A: TMat, B: TMat) -> TMat:
    n = len(A)
    out: TMat = [[None for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            acc: TVal = None
            for k in range(n):
                acc = t_add(acc, t_mul(A[i][k], B[k][j]))
            out[i][j] = acc
    return out


def t_mat_add(A: TMat, B: TMat) -> TMat:
    n = len(A)
    return [[t_add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def t_mat_vec(A: TMat, v: list[Fraction]) -> list[TVal]:
    n = len(A)
    out: list[TVal] = []
    for i in range(n):
        acc: TVal = None
        for j in range(n):
            acc = t_add(acc, t_mul(A[i][j], v[j]))
        out.append(acc)
    return out


def t_mat_shift(A: TMat, mu: Fraction) -> TMat:
    n = len(A)
    return [[None if A[i][j] is None else A[i][j] - mu for j in range(n)] for i in range(n)]


def hilbert_norm(v: list[Fraction]) -> Fraction:
    return max(v) - min(v)


def is_strongly_connected(A: TMat) -> bool:
    n = len(A)
    for start in range(n):
        seen = {start}
        stack = [start]
        while stack:
            u = stack.pop()
            for v in range(n):
                if A[u][v] is not None and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) != n:
            return False
    return True


def karp_max_cycle_mean(A: TMat) -> Fraction:
    """Exact Karp (1978) maximum cycle mean for strongly connected matrix A over exact Q."""
    n = len(A)
    # dp[k][j] = max weight of a length-k walk from vertex 0 to vertex j
    # Note: for general (possibly reducible) A, run from a virtual super-source reaching all vertices!
    dp: list[list[TVal]] = [[None for _ in range(n)] for _ in range(n + 1)]
    for j in range(n):
        dp[0][j] = Fraction(0, 1)
    for k in range(1, n + 1):
        for j in range(n):
            best: TVal = None
            for i in range(n):
                cand = t_mul(dp[k - 1][i], A[i][j])
                best = t_add(best, cand)
            dp[k][j] = best

    mu: Fraction | None = None
    for j in range(n):
        dn = dp[n][j]
        if dn is None:
            continue
        # min_{0 <= k <= n-1} (dp[n][j] - dp[k][j]) / (n - k)
        min_ratio: Fraction | None = None
        for k in range(n):
            dk = dp[k][j]
            if dk is None:
                continue
            r = frac_div(dn - dk, Fraction(n - k, 1))
            if min_ratio is None or r < min_ratio:
                min_ratio = r
        if min_ratio is not None:
            if mu is None or min_ratio > mu:
                mu = min_ratio
    if mu is None:
        raise ValueError("Graph has no directed cycles")
    return mu


def kleene_star_and_plus(Abar: TMat) -> tuple[TMat, TMat]:
    """Compute exact Kleene star Abar* = ⨁_{k=0}^{n-1} Abar^k and Abar+ = ⨁_{k=1}^n Abar^k."""
    n = len(Abar)
    powers: list[TMat] = [t_mat_id(n)]
    for _ in range(n):
        powers.append(t_mat_mul(Abar, powers[-1]))
    star = powers[0]
    for k in range(1, n):
        star = t_mat_add(star, powers[k])
    plus = powers[1]
    for k in range(2, n + 1):
        plus = t_mat_add(plus, powers[k])
    return star, plus


def critical_vertices_and_edges(Abar: TMat, star: TMat, plus: TMat) -> tuple[list[int], list[list[bool]]]:
    """Identify critical vertices (plus[c][c] == 0) and critical edges (Abar[u][v] + star[v][u] == 0)."""
    n = len(Abar)
    crit_v = [i for i in range(n) if plus[i][i] == Fraction(0, 1)]
    crit_e = [[False for _ in range(n)] for _ in range(n)]
    for u in range(n):
        for v in range(n):
            auv = Abar[u][v]
            kvu = star[v][u]
            if auv is not None and kvu is not None and auv + kvu == Fraction(0, 1):
                crit_e[u][v] = True
    return crit_v, crit_e


def tarjan_sccs(n: int, adj: list[list[bool]]) -> list[list[int]]:
    """Compute strongly connected components of directed graph (n, adj)."""
    index_counter = [0]
    stack: list[int] = []
    on_stack = [False] * n
    indices = [-1] * n
    lowlink = [0] * n
    sccs: list[list[int]] = []

    def strongconnect(v: int) -> None:
        indices[v] = index_counter[0]
        lowlink[v] = index_counter[0]
        index_counter[0] += 1
        stack.append(v)
        on_stack[v] = True
        for w in range(n):
            if not adj[v][w]:
                continue
            if indices[w] == -1:
                strongconnect(w)
                if lowlink[w] < lowlink[v]:
                    lowlink[v] = lowlink[w]
            elif on_stack[w]:
                if indices[w] < lowlink[v]:
                    lowlink[v] = indices[w]
        if lowlink[v] == indices[v]:
            comp: list[int] = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            comp.sort()
            sccs.append(comp)

    for v in range(n):
        if indices[v] == -1:
            strongconnect(v)
    sccs.sort()
    return sccs


# ---------------------------------------------------------------------------
# Exact Rational Matrix Algebra (Traces, Newton Charpoly, Maslov)
# ---------------------------------------------------------------------------

def q_mat_id(n: int) -> QMat:
    return [[Fraction(1, 1) if i == j else Fraction(0, 1) for j in range(n)] for i in range(n)]


def q_mat_mul(A: QMat, B: QMat) -> QMat:
    n = len(A)
    out = [[Fraction(0, 1) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = Fraction(0, 1)
            for k in range(n):
                s = s + A[i][k] * B[k][j]
            out[i][j] = s
    return out


def q_mat_trace(A: QMat) -> Fraction:
    s = Fraction(0, 1)
    for i in range(len(A)):
        s = s + A[i][i]
    return s


def newton_charpoly_from_traces(traces: list[Fraction]) -> list[Fraction]:
    """Compute Newton elementary symmetric coefficients [e_0, e_1, ..., e_n] from traces[0..n-1] = [p_1..p_n]."""
    n = len(traces)
    e: list[Fraction] = [Fraction(1, 1)]
    for k in range(1, n + 1):
        acc = Fraction(0, 1)
        for j in range(k):
            sign = Fraction(1, 1) if (j % 2 == 0) else Fraction(-1, 1)
            acc = acc + sign * e[k - 1 - j] * traces[j]
        e.append(frac_div(acc, Fraction(k, 1)))
    return e


def enumerate_simple_cycles(A: TMat) -> list[list[int]]:
    """Enumerate all directed elementary cycles (canonicalized by min vertex) for n <= 8."""
    n = len(A)
    cycles: list[list[int]] = []
    for start in range(n):
        # DFS only visiting vertices >= start
        path = [start]
        visited = {start}

        def dfs(curr: int) -> None:
            for nxt in range(start, n):
                if A[curr][nxt] is None:
                    continue
                if nxt == start:
                    cycles.append(list(path))
                elif nxt not in visited:
                    visited.add(nxt)
                    path.append(nxt)
                    dfs(nxt)
                    path.pop()
                    visited.remove(nxt)

        dfs(start)
    return cycles


def cycle_weight(A: TMat, cyc: list[int]) -> Fraction:
    L = len(cyc)
    w = Fraction(0, 1)
    for idx in range(L):
        u = cyc[idx]
        v = cyc[(idx + 1) % L]
        val = A[u][v]
        if val is None:
            raise ValueError("Missing edge in cycle")
        w = w + val
    return w


# ---------------------------------------------------------------------------
# Deterministic Integer LCG Benchmark Generators (ZERO `random` module!)
# ---------------------------------------------------------------------------

class IntLCG:
    """Deterministic 64-bit integer linear congruential generator (exact int only)."""

    def __init__(self, seed: int) -> None:
        self.state = seed & ((1 << 64) - 1)

    def next_u64(self) -> int:
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.state

    def randint(self, lo: int, hi: int) -> int:
        span = hi - lo + 1
        return lo + ((self.next_u64() >> 16) % span)


def gen_sparse_benchmark(n: int, idx: int, rng: IntLCG) -> TMat:
    """Generate strongly connected sparse integer matrix in R_max^{n x n}."""
    A: TMat = [[None for _ in range(n)] for _ in range(n)]
    # Plant Hamiltonian ring for guaranteed strong connectivity
    for i in range(n):
        A[i][(i + 1) % n] = Fraction(rng.randint(-6, 6), 1)
    # Every 4th instance plants two critical-like self-loops + bridge to exercise S_inf != A_crit
    if idx % 4 == 0:
        for i in range(n):
            A[i][(i + 1) % n] = Fraction(rng.randint(-4, -1), 1)
        A[0][0] = Fraction(0, 1)
        A[1][1] = Fraction(0, 1)
        A[0][1] = Fraction(0, 1)  # tight off-cycle bridge when u = 0!
        A[1][0] = Fraction(-2, 1)
    # Add deterministic sparse chords (~45% edge density overall)
    for i in range(n):
        for j in range(n):
            if A[i][j] is None:
                if rng.randint(0, 99) < 42:
                    w = rng.randint(-7, 5 if idx % 4 != 0 else -1)
                    A[i][j] = Fraction(w, 1)
    return A


def gen_dense_rational_benchmark(n: int, idx: int, rng: IntLCG) -> TMat:
    """Generate dense finite-entry exact rational matrix in Q^{n x n} (denominators 1..4)."""
    dens = [1, 2, 3, 4]
    A: TMat = [[None for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(n):
            d = dens[rng.randint(0, 3)]
            num = rng.randint(-6 * d, 6 * d)
            A[i][j] = Fraction(num, d)
    if idx % 5 == 0:
        # Plant integer entries for extra critical-SCC richness
        for i in range(n):
            for j in range(n):
                A[i][j] = Fraction(rng.randint(-4, 2), 1)
        A[0][0] = Fraction(3, 1)
        A[1][1] = Fraction(3, 1)
        A[0][1] = Fraction(3, 1)
    return A


def showcase_matrices() -> dict[str, dict[str, Any]]:
    """Two explicit 6x6 integer showcase matrices printed verbatim in the PDF."""
    # Showcase M6_A: Sparse 6x6 integer matrix with TWO critical SCCs ({0,1} 2-cycle & {2,3,4} 3-cycle,
    # both mean mu = 2), tight non-critical edges (4 -> 5) and (5 -> 0) for u=(Abar*)_{.,0} (so S_inf != A_crit!),
    # plus non-critical vertex 5 with self-loop -1 (self-loop threshold delta*_{55} = 3) and chord (1 -> 2).
    M6_A: TMat = [
        [None,           Fraction(2, 1), None,           None,           None,           None],
        [Fraction(2, 1), None,           Fraction(2, 1), None,           None,           Fraction(0, 1)],
        [None,           None,           None,           Fraction(3, 1), None,           None],
        [None,           None,           None,           None,           Fraction(1, 1), None],
        [None,           None,           Fraction(2, 1), None,           None,           Fraction(1, 1)],
        [Fraction(1, 1), None,           None,           None,           None,           Fraction(-1, 1)],
    ]
    # Showcase M6_B: Dense finite-entry 6x6 integer matrix with exact mu = 3, critical 2-cycle (0<->1)
    # + critical 2-cycle (2<->3) + critical 2-cycle (4<->5) forming a critical cycle cover!
    # Every off-cycle entry is <= 2, giving exact assignment equality sum_i A_{i,sigma(i)} = 18 = 6*3,
    # strict Hilbert oscillation ceiling attainment, exact Maslov B=2 sandwiches, and exact thresholds!
    M6_B: TMat = [
        [Fraction(1, 1), Fraction(4, 1), Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)],
        [Fraction(2, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1),  Fraction(-1, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(1, 1), Fraction(5, 1), Fraction(0, 1),  Fraction(1, 1)],
        [Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(0, 1)],
        [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)],
        [Fraction(0, 1), Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(3, 1), Fraction(1, 1)],
    ]
    return {
        "M6_A_sparse_dual_scc_bridge": {
            "matrix": M6_A,
            "kind": "sparse_int",
            "description": (
                "6x6 sparse irreducible integer matrix with two critical SCCs ({0,1} 2-cycle and {2,3,4} 3-cycle, "
                "mu=2), tight non-critical edges (4->5) and (5->0) for u=(Abar*)_{.,0} causing S_inf != A_crit "
                "entrywise while charpoly matches, and non-critical vertex 5 with self-loop weight -1."
            ),
        },
        "M6_B_dense_critical_cover": {
            "matrix": M6_B,
            "kind": "dense_int",
            "description": (
                "6x6 dense finite-entry integer matrix with mu=3 and disjoint critical 2-cycles {0,1}, {2,3}, {4,5} "
                "achieving exact assignment-cycle equality 18 = 6*3, exact Hilbert oscillation attainment, "
                "and exact rational Maslov B=2 sandwiches."
            ),
        },
    }


# ---------------------------------------------------------------------------
# Full Certificate Verification Engine for a Single Matrix
# ---------------------------------------------------------------------------

def verify_single_matrix(
    A: TMat,
    is_dense: bool,
    is_integer: bool,
    check_full_assignments: bool,
    check_maslov: bool,
    detailed: bool = False,
) -> dict[str, Any]:
    n = len(A)
    assert is_strongly_connected(A), "Benchmark matrix must be strongly connected"

    # 1. Exact Karp cycle mean, shifted Abar, Kleene star/plus, critical eigenvector u
    mu = karp_max_cycle_mean(A)
    Abar = t_mat_shift(A, mu)
    star, plus = kleene_star_and_plus(Abar)

    # Check Abar* idempotence, diagonal = 0, and Abar ⊗ Abar* = Abar+ (Thm 4)
    star_sq = t_mat_mul(star, star)
    abar_star = t_mat_mul(Abar, star)
    assert star_sq == star, "Kleene star idempotence failed"
    assert abar_star == plus, "Abar ⊗ Abar* = Abar+ failed"
    for i in range(n):
        assert star[i][i] == Fraction(0, 1), "Kleene star diagonal != 0"
        for j in range(n):
            assert star[i][j] is not None, "Irreducible matrix must have finite Kleene star"

    crit_v, crit_e = critical_vertices_and_edges(Abar, star, plus)
    assert len(crit_v) >= 1, "At least one critical vertex must exist"

    # Eigenvector u = column c0 of Abar* (Thm 4(v) & Thm 3(iii))
    c0 = crit_v[0]
    u: list[Fraction] = [star[i][c0] for i in range(n)]  # type: ignore[misc]
    Au = t_mat_vec(A, u)
    for i in range(n):
        assert Au[i] == mu + u[i], f"Eigenvector equation failed at row {i}"

    # Collatz-Wielandt duality exact verification (Thm 3)
    cw_upper: Fraction | None = None
    cw_lower: Fraction | None = None
    for i in range(n):
        row_max: Fraction | None = None
        for j in range(n):
            aij = A[i][j]
            if aij is not None:
                val = aij + u[j] - u[i]
                assert val <= mu, "Potential inequality violated"
                if cw_upper is None or val > cw_upper:
                    cw_upper = val
                if row_max is None or val > row_max:
                    row_max = val
        assert row_max == mu, "Collatz-Wielandt row max != mu"
        if cw_lower is None or row_max < cw_lower:
            cw_lower = row_max
    assert cw_upper == mu and cw_lower == mu

    # 2. Kleene quotient pseudometric d_A, Critical SCC zero-distance law (Thm 5),
    #    AND Exact Hilbert-Kleene Column Identity (Thm 19)!
    K: QMat = [[star[i][j] for j in range(n)] for i in range(n)]  # type: ignore[misc]
    dA: QMat = [[-(K[i][j] + K[j][i]) for j in range(n)] for i in range(n)]
    crit_sccs = tarjan_sccs(n, crit_e)
    # Build reachability in crit_e to check same critical SCC
    crit_reach = [[False] * n for _ in range(n)]
    for s in range(n):
        stack = [s]
        seen: set[int] = set()
        while stack:
            cur = stack.pop()
            for nxt in range(n):
                if crit_e[cur][nxt] and nxt not in seen:
                    seen.add(nxt)
                    crit_reach[s][nxt] = True
                    stack.append(nxt)

    min_dA_slack = Fraction(0, 1)
    hilbert_col_mismatches = 0
    for i in range(n):
        assert dA[i][i] == Fraction(0, 1)
        for j in range(n):
            assert dA[i][j] == dA[j][i]
            assert dA[i][j] >= Fraction(0, 1)
            # Exact Hilbert-Kleene column identity: ||col_i - col_j||_H == dA[i][j]
            col_diff = [K[r][i] - K[r][j] for r in range(n)]
            if hilbert_norm(col_diff) != dA[i][j]:
                hilbert_col_mismatches += 1
            if i != j:
                same_crit_scc = crit_reach[i][j] and crit_reach[j][i]
                assert (dA[i][j] == Fraction(0, 1)) == same_crit_scc, "Zero-distance SCC law failed"
            for k in range(n):
                tri_slack = dA[i][j] + dA[j][k] - dA[i][k]
                assert tri_slack >= Fraction(0, 1), "Triangle inequality failed"
                if tri_slack < min_dA_slack:
                    min_dA_slack = tri_slack
    assert hilbert_col_mismatches == 0

    # 3. Finite-entry Hilbert oscillation ceiling, sharpness witness & non-expansiveness (Thm 6)
    hilbert_ceiling_delta: Fraction | None = None
    hilbert_sharp_attained = False
    hilbert_nonexp_checked = False
    if is_dense:
        Af: QMat = [[A[i][j] for j in range(n)] for i in range(n)]  # type: ignore[misc]
        best_delta = Fraction(-1, 1)
        best_trip = (0, 0, 0)
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    gap = Af[i][k] - Af[j][k]
                    if gap > best_delta:
                        best_delta = gap
                        best_trip = (i, j, k)
        hilbert_ceiling_delta = best_delta
        i0, j0, k0 = best_trip
        # Sharpness witness M >= max_{a,b} (A[a][b] - A[a][k0])
        M_peak = Fraction(0, 1)
        for a in range(n):
            for b in range(n):
                g = Af[a][b] - Af[a][k0]
                if g > M_peak:
                    M_peak = g
        x_sharp = [M_peak if k == k0 else Fraction(0, 1) for k in range(n)]
        Ax_sharp = [max(Af[i][k] + x_sharp[k] for k in range(n)) for i in range(n)]
        assert hilbert_norm(Ax_sharp) == best_delta, "Sharpness witness did not attain Delta"
        hilbert_sharp_attained = True

        # Non-expansiveness on two distinct deterministic test vectors x, y
        x_t = [Fraction(i * 3 - n, 2) for i in range(n)]
        y_t = [Fraction((i * 5 + 1) % (n + 2) - 2, 3) for i in range(n)]
        Ax_t = [max(Af[i][k] + x_t[k] for k in range(n)) for i in range(n)]
        Ay_t = [max(Af[i][k] + y_t[k] for k in range(n)) for i in range(n)]
        assert hilbert_norm(Ax_t) <= best_delta
        assert hilbert_norm(Ay_t) <= best_delta
        diff_out = [Ax_t[i] - Ay_t[i] for i in range(n)]
        diff_in = [x_t[i] - y_t[i] for i in range(n)]
        assert hilbert_norm(diff_out) <= hilbert_norm(diff_in), "Hilbert non-expansiveness failed"
        hilbert_nonexp_checked = True

    # 4. Tight-subgraph S_inf vs Critical-subgraph A_crit exact trace & Newton charpoly (Thms 9 & 10)
    S_inf: QMat = [
        [
            Fraction(1, 1) if (Abar[i][j] is not None and Abar[i][j] + u[j] - u[i] == Fraction(0, 1)) else Fraction(0, 1)
            for j in range(n)
        ]
        for i in range(n)
    ]
    A_crit_mat: QMat = [
        [Fraction(1, 1) if crit_e[i][j] else Fraction(0, 1) for j in range(n)]
        for i in range(n)
    ]
    s_inf_differs_from_acrit = (S_inf != A_crit_mat)
    traces_S: list[Fraction] = []
    traces_C: list[Fraction] = []
    pS = q_mat_id(n)
    pC = q_mat_id(n)
    for _ in range(1, n + 1):
        pS = q_mat_mul(pS, S_inf)
        pC = q_mat_mul(pC, A_crit_mat)
        trS = q_mat_trace(pS)
        trC = q_mat_trace(pC)
        assert trS == trC, "tr(S_inf^k) != tr(A_crit^k)"
        traces_S.append(trS)
        traces_C.append(trC)
    charpoly_S = newton_charpoly_from_traces(traces_S)
    charpoly_C = newton_charpoly_from_traces(traces_C)
    assert charpoly_S == charpoly_C, "Newton charpoly mismatch between S_inf and A_crit"

    # 5. Exact Maslov B=2 dequantization sandwiches & Hadamard-power monotonicity (Thms 7, 8, 11)
    maslov_checked = False
    maslov_data: dict[str, Any] = {}
    if check_maslov and is_integer:
        # Construct exact Maslov matrix M_1(i,j) = 2^{A_{ij}} (exact Fraction!) and M_2 = M_1^{o 2} = 2^{2 A_{ij}}
        M1: QMat = [
            [frac_pow(Fraction(2, 1), A[i][j].numerator) if A[i][j] is not None else Fraction(0, 1) for j in range(n)]
            for i in range(n)
        ]
        M2: QMat = [[M1[i][j] * M1[i][j] for j in range(n)] for i in range(n)]
        # Verify entrywise Maslov sandwich for k = 1, 2, 3 and Hadamard submultiplicativity (M1^{o2})^k <= (M1^k)^{o2}
        A_pow = t_mat_id(n)
        M1_pow = q_mat_id(n)
        M2_pow = q_mat_id(n)
        max_k = 3
        k_records: list[dict[str, Any]] = []
        for k in range(1, max_k + 1):
            A_pow = t_mat_mul(A_pow, A)
            M1_pow = q_mat_mul(M1_pow, M1)
            M2_pow = q_mat_mul(M2_pow, M2)
            nk_m1 = Fraction(1, 1)
            for _ in range(k - 1):
                nk_m1 = nk_m1 * Fraction(n, 1)
            for i in range(n):
                for j in range(n):
                    # Hadamard submultiplicativity (Thm 7(ii))
                    assert M2_pow[i][j] <= M1_pow[i][j] * M1_pow[i][j], "Hadamard submultiplicativity failed"
                    w = A_pow[i][j]
                    if w is None:
                        assert M1_pow[i][j] == Fraction(0, 1)
                    else:
                        ew = frac_pow(Fraction(2, 1), w.numerator)
                        assert ew <= M1_pow[i][j], "Maslov lower bound failed"
                        assert M1_pow[i][j] <= nk_m1 * ew, "Maslov upper bound failed"
            # Trace upper ceiling if k*mu is integer: tr(M1^k) <= n^{k+1} * 2^{k*mu}
            k_mu = Fraction(k, 1) * mu
            if k_mu.denominator == 1:
                tr1 = q_mat_trace(M1_pow)
                n_kp1 = Fraction(1, 1)
                for _ in range(k + 1):
                    n_kp1 = n_kp1 * Fraction(n, 1)
                e_kmu = frac_pow(Fraction(2, 1), k_mu.numerator)
                assert tr1 <= n_kp1 * e_kmu, "Maslov trace ceiling failed"
                has_crit_len_k = any(A_pow[i][i] == k_mu for i in range(n))
                if has_crit_len_k:
                    assert e_kmu <= tr1, "Maslov critical-length trace lower bound failed"
                if detailed:
                    k_records.append({
                        "k": k,
                        "has_critical_closed_walk_of_len_k": has_crit_len_k,
                        "trace_M1_pow_k": frac_str(tr1),
                        "lower_2_pow_kmu_if_crit_len_k": frac_str(e_kmu) if has_crit_len_k else None,
                        "upper_nkp1_2_pow_kmu": frac_str(n_kp1 * e_kmu),
                    })
        # Also verify Hadamard Collatz-Wielandt bracket (Thm 7(iii)): M1 v <= R v => M2 v^{o2} <= R^2 v^{o2}
        v_ones = [Fraction(1, 1) for _ in range(n)]
        R_max = max(sum(M1[i], Fraction(0, 1)) for i in range(n))
        for i in range(n):
            lhs2 = sum(M2[i][j] * v_ones[j] * v_ones[j] for j in range(n))
            assert lhs2 <= R_max * R_max * v_ones[i] * v_ones[i], "Hadamard CW bracket failed"
        maslov_checked = True
        if detailed:
            maslov_data = {"base": 2, "beta": 1, "k_records": k_records}

    # 6. Exact Single-Edge Kleene Thresholds (including self-loops u = v!) (Thms 14 & 15)
    # Test all self-loops + representative off-diagonal edges (or ALL edges when detailed)
    edge_tests: list[tuple[int, int]] = []
    if detailed:
        for i in range(n):
            for j in range(n):
                if A[i][j] is not None:
                    edge_tests.append((i, j))
    else:
        # All self-loops present + first 6 finite off-diagonal edges
        for i in range(n):
            if A[i][i] is not None:
                edge_tests.append((i, i))
        off_cnt = 0
        for i in range(n):
            for j in range(n):
                if i != j and A[i][j] is not None and off_cnt < 6:
                    edge_tests.append((i, j))
                    off_cnt += 1
        # Ensure at least one self-loop is tested even if sparse had none (by inserting weight mu-2)
        if not any(u_e == v_e for u_e, v_e in edge_tests):
            edge_tests.append((0, 0))

    threshold_records: list[dict[str, Any]] = []
    jump_eps = Fraction(1, 4)
    for u_e, v_e in edge_tests:
        auv_bar = Abar[u_e][v_e]
        w_star_bar = -K[v_e][u_e]  # threshold weight in Abar
        w_star_A = mu + w_star_bar
        if auv_bar is not None:
            delta_star = w_star_bar - auv_bar  # = -(auv_bar + K[v_e][u_e])
            assert delta_star >= Fraction(0, 1), "Negative single-edge threshold!"
            assert (delta_star == Fraction(0, 1)) == crit_e[u_e][v_e], "Zero threshold != critical edge!"
            if u_e == v_e:
                assert delta_star == -auv_bar, "Self-loop threshold != -Abar[u][u]"
        else:
            delta_star = None
        # Verify plateau invariance at w_star_A and strict jump at w_star_A + 1/4!
        A_at = [list(row) for row in A]
        A_at[u_e][v_e] = w_star_A
        assert karp_max_cycle_mean(A_at) == mu, "Plateau invariance violated at exact threshold!"
        A_above = [list(row) for row in A]
        A_above[u_e][v_e] = w_star_A + jump_eps
        mu_above = karp_max_cycle_mean(A_above)
        assert mu_above > mu, "Strict super-threshold increase violated!"
        if detailed:
            threshold_records.append({
                "u": u_e,
                "v": v_e,
                "is_self_loop": (u_e == v_e),
                "is_critical": crit_e[u_e][v_e],
                "original_A_uv": None if A[u_e][v_e] is None else frac_str(A[u_e][v_e]),  # type: ignore[arg-type]
                "delta_star": None if delta_star is None else frac_str(delta_star),
                "mu_at_threshold": frac_str(mu),
                "mu_at_threshold_plus_quarter": frac_str(mu_above),
            })

    # 7. Exact Directional Perturbation Threshold & Zero-Residual Right Derivative (Thms 12 & 13)
    dir_deriv_checked = False
    dir_deriv_info: dict[str, Any] = {}
    if n <= 6:
        cycles = enumerate_simple_cycles(A)
        crit_cycles: list[list[int]] = []
        noncrit_means: list[Fraction] = []
        for cyc in cycles:
            cw = cycle_weight(A, cyc)
            cm = frac_div(cw, Fraction(len(cyc), 1))
            if cm == mu:
                crit_cycles.append(cyc)
            else:
                assert cm < mu
                noncrit_means.append(cm)
        # Deterministic integer perturbation Delta on the same support (||Delta||_inf <= 2)
        Delta: TMat = [
            [
                None if A[i][j] is None else Fraction(((i * 3 + j * 5 + 1) % 5) - 2, 1)
                for j in range(n)
            ]
            for i in range(n)
        ]
        D_inf = Fraction(2, 1)
        exact_dir_deriv = max(frac_div(cycle_weight(Delta, cyc), Fraction(len(cyc), 1)) for cyc in crit_cycles)
        if noncrit_means:
            eta_gap = mu - max(noncrit_means)
            assert eta_gap > Fraction(0, 1)
            # Choose eps = eta_gap / (2*D_inf + 2) < eta_gap / (2*D_inf + 1)
            eps = frac_div(eta_gap, Fraction(2, 1) * D_inf + Fraction(2, 1))
        else:
            eta_gap = None
            eps = Fraction(1, 8)
        A_pert: TMat = [
            [
                None if A[i][j] is None else A[i][j] + eps * Delta[i][j]  # type: ignore[operator]
                for j in range(n)
            ]
            for i in range(n)
        ]
        mu_pert = karp_max_cycle_mean(A_pert)
        # Verify 1-Lipschitz bound (Thm 12(i))
        assert mu - eps * D_inf <= mu_pert <= mu + eps * D_inf
        # Verify EXACT ZERO residual on right directional derivative!
        quot = frac_div(mu_pert - mu, eps)
        assert quot == exact_dir_deriv, f"Directional derivative residual nonzero: {quot} vs {exact_dir_deriv}"
        dir_deriv_checked = True
        if detailed:
            dir_deriv_info = {
                "eta_gap": None if eta_gap is None else frac_str(eta_gap),
                "D_inf": frac_str(D_inf),
                "eps": frac_str(eps),
                "exact_right_derivative": frac_str(exact_dir_deriv),
                "exact_residual": "0",
                "num_critical_simple_cycles": len(crit_cycles),
                "num_noncritical_simple_cycles": len(noncrit_means),
            }

    # 8. Exact Assignment-Cycle Duality (Thms 16 & 17) for n <= 6
    assignment_checked = False
    assignment_has_cover = False
    assignment_max: Fraction | None = None
    if check_full_assignments and n <= 6:
        best_assign: Fraction | None = None
        crit_cover_found = False
        for perm in itertools.permutations(range(n)):
            s = Fraction(0, 1)
            valid = True
            all_crit = True
            for i in range(n):
                val = A[i][perm[i]]
                if val is None:
                    valid = False
                    break
                s = s + val
                if not crit_e[i][perm[i]]:
                    all_crit = False
            if not valid:
                continue
            # Universal upper bound (Thm 16)
            assert s <= Fraction(n, 1) * mu, "Assignment exceeded n * mu!"
            # Exact biconditional equality iff critical cycle cover (Thm 17)
            assert (s == Fraction(n, 1) * mu) == all_crit, "Assignment-cycle biconditional failed!"
            if all_crit:
                crit_cover_found = True
            if best_assign is None or s > best_assign:
                best_assign = s
        assignment_checked = True
        assignment_has_cover = crit_cover_found
        assignment_max = best_assign

    # 9. Tropical Power-Growth Envelopes & Periodic Critical Attainment (Thm 18)
    hu = hilbert_norm(u)
    Ak = t_mat_id(n)
    for k in range(1, 2 * n + 1):
        Ak = t_mat_mul(Ak, A)
        k_mu = Fraction(k, 1) * mu
        for i in range(n):
            if Ak[i][i] is not None:
                assert Ak[i][i] <= k_mu, "Diagonal power ceiling violated"
            for j in range(n):
                val = Ak[i][j]
                if val is not None:
                    assert val <= k_mu + u[i] - u[j], "Entrywise potential power bound violated"
                    assert val <= k_mu + hu, "Uniform Hilbert power bound violated"
    # Periodic attainment on a critical simple cycle (for n <= 6)
    periodic_checked = False
    if n <= 6:
        cycles_c = [c for c in enumerate_simple_cycles(A) if frac_div(cycle_weight(A, c), Fraction(len(c), 1)) == mu]
        c_rep = cycles_c[0]
        g = len(c_rep)
        v_rep = c_rep[0]
        # Check m = 1, 2
        Ag = t_mat_id(n)
        for _ in range(g):
            Ag = t_mat_mul(Ag, A)
        A2g = t_mat_mul(Ag, Ag)
        assert Ag[v_rep][v_rep] == Fraction(g, 1) * mu
        assert A2g[v_rep][v_rep] == Fraction(2 * g, 1) * mu
        periodic_checked = True

    res: dict[str, Any] = {
        "n": n,
        "mu": frac_str(mu),
        "num_critical_vertices": len(crit_v),
        "num_critical_sccs": len([s for s in crit_sccs if len(s) > 1 or crit_e[s[0]][s[0]]]),
        "hilbert_norm_u": frac_str(hu),
        "s_inf_differs_from_acrit": s_inf_differs_from_acrit,
        "hilbert_col_identity_exact": True,
        "hilbert_sharp_attained": hilbert_sharp_attained,
        "hilbert_nonexp_checked": hilbert_nonexp_checked,
        "maslov_checked": maslov_checked,
        "edge_thresholds_checked": len(edge_tests),
        "dir_deriv_checked": dir_deriv_checked,
        "assignment_checked": assignment_checked,
        "assignment_has_cover": assignment_has_cover,
        "periodic_checked": periodic_checked,
    }
    if detailed:
        res["u_potential"] = [frac_str(x) for x in u]
        res["dA_matrix"] = [[frac_str(dA[i][j]) for j in range(n)] for i in range(n)]
        res["crit_vertices"] = crit_v
        res["crit_sccs_nontrivial"] = [s for s in crit_sccs if len(s) > 1 or crit_e[s[0]][s[0]]]
        res["S_inf_matrix"] = [[int(S_inf[i][j].numerator) for j in range(n)] for i in range(n)]
        res["A_crit_matrix"] = [[int(A_crit_mat[i][j].numerator) for j in range(n)] for i in range(n)]
        res["traces_1_to_n"] = [frac_str(x) for x in traces_S]
        res["newton_charpoly_e0_to_en"] = [frac_str(x) for x in charpoly_S]
        res["hilbert_ceiling_delta"] = None if hilbert_ceiling_delta is None else frac_str(hilbert_ceiling_delta)
        res["assignment_max"] = None if assignment_max is None else frac_str(assignment_max)
        res["n_times_mu"] = frac_str(Fraction(n, 1) * mu)
        res["dir_deriv_info"] = dir_deriv_info
        res["maslov_data"] = maslov_data
        res["threshold_records"] = threshold_records
    return res


def run_all_verifications(out_path: Path | None = None) -> dict[str, Any]:
    # 0. Self AST audit
    script_path = Path(__file__).resolve()
    ast_report = ast_audit_source(script_path.read_text(encoding="utf-8"), filename=script_path.name)
    assert ast_report["passed"], f"Self AST audit failed: {ast_report['violations']}"

    # 1. Explicit 2x2 counterexample S_inf != A_crit (Thm 9(iii))
    A_cex: TMat = [[Fraction(0, 1), Fraction(0, 1)], [Fraction(-1, 1), Fraction(0, 1)]]
    cex_res = verify_single_matrix(A_cex, is_dense=True, is_integer=True, check_full_assignments=True, check_maslov=True, detailed=True)
    assert cex_res["s_inf_differs_from_acrit"] is True

    # 2. Two explicit 6x6 showcase matrices
    showcases_in = showcase_matrices()
    showcases_out: dict[str, Any] = {}
    for key, spec in showcases_in.items():
        mat = spec["matrix"]
        is_d = (spec["kind"] == "dense_int")
        v = verify_single_matrix(mat, is_dense=is_d, is_integer=True, check_full_assignments=True, check_maslov=True, detailed=True)
        v["description"] = spec["description"]
        v["matrix_entries"] = [[None if x is None else frac_str(x) for x in row] for row in mat]
        showcases_out[key] = v
    assert showcases_out["M6_A_sparse_dual_scc_bridge"]["s_inf_differs_from_acrit"] is True
    assert showcases_out["M6_B_dense_critical_cover"]["assignment_has_cover"] is True

    # 3. Disaggregated 240-matrix benchmark suite (120 sparse R_max + 120 dense Q, n = 3..8, 20 each)
    rng_sparse = IntLCG(2026120601)
    rng_dense = IntLCG(2026120602)

    sparse_summary: dict[str, Any] = {}
    dense_summary: dict[str, Any] = {}
    total_sparse = 0
    total_dense = 0
    total_edge_thresholds = 0
    total_dir_deriv = 0
    total_assignments = 0
    total_maslov = 0
    total_s_inf_ne_acrit_sparse = 0
    total_s_inf_ne_acrit_dense = 0
    total_covers_sparse = 0
    total_covers_dense = 0

    for n in range(3, 9):
        sp_s_diff = 0
        sp_covers = 0
        sp_edges = 0
        sp_dir = 0
        sp_mas = 0
        for idx in range(20):
            A = gen_sparse_benchmark(n, idx, rng_sparse)
            r = verify_single_matrix(
                A,
                is_dense=False,
                is_integer=True,
                check_full_assignments=(n <= 6),
                check_maslov=(n <= 6),
                detailed=False,
            )
            total_sparse += 1
            sp_edges += r["edge_thresholds_checked"]
            total_edge_thresholds += r["edge_thresholds_checked"]
            if r["s_inf_differs_from_acrit"]:
                sp_s_diff += 1
                total_s_inf_ne_acrit_sparse += 1
            if r["assignment_has_cover"]:
                sp_covers += 1
                total_covers_sparse += 1
            if r["assignment_checked"]:
                total_assignments += 1
            if r["dir_deriv_checked"]:
                sp_dir += 1
                total_dir_deriv += 1
            if r["maslov_checked"]:
                sp_mas += 1
                total_maslov += 1
        sparse_summary[f"n={n}"] = {
            "count": 20,
            "all_passed": True,
            "s_inf_ne_acrit_same_charpoly": sp_s_diff,
            "critical_cycle_covers": sp_covers,
            "edge_thresholds_verified": sp_edges,
            "dir_deriv_zero_residual_verified": sp_dir,
            "maslov_b2_verified": sp_mas,
        }

        dn_s_diff = 0
        dn_covers = 0
        dn_edges = 0
        dn_dir = 0
        dn_mas = 0
        for idx in range(20):
            A = gen_dense_rational_benchmark(n, idx, rng_dense)
            all_int = all(A[i][j] is not None and A[i][j].denominator == 1 for i in range(n) for j in range(n))  # type: ignore[union-attr]
            r = verify_single_matrix(
                A,
                is_dense=True,
                is_integer=all_int,
                check_full_assignments=(n <= 6),
                check_maslov=(n <= 6 and all_int),
                detailed=False,
            )
            total_dense += 1
            dn_edges += r["edge_thresholds_checked"]
            total_edge_thresholds += r["edge_thresholds_checked"]
            if r["s_inf_differs_from_acrit"]:
                dn_s_diff += 1
                total_s_inf_ne_acrit_dense += 1
            if r["assignment_has_cover"]:
                dn_covers += 1
                total_covers_dense += 1
            if r["assignment_checked"]:
                total_assignments += 1
            if r["dir_deriv_checked"]:
                dn_dir += 1
                total_dir_deriv += 1
            if r["maslov_checked"]:
                dn_mas += 1
                total_maslov += 1
        dense_summary[f"n={n}"] = {
            "count": 20,
            "all_passed": True,
            "hilbert_sharp_and_nonexp_passed": 20,
            "s_inf_ne_acrit_same_charpoly": dn_s_diff,
            "critical_cycle_covers": dn_covers,
            "edge_thresholds_verified": dn_edges,
            "dir_deriv_zero_residual_verified": dn_dir,
            "maslov_b2_verified": dn_mas,
        }

    report: dict[str, Any] = {
        "schema_version": "tropical-kleene-maslov-v2.0",
        "paper_id": "ARR-2026-33RNAF4XQY9CXVXA",
        "ast_self_audit": ast_report,
        "counterexample_2x2_S_inf_ne_A_crit": cex_res,
        "showcases_6x6": showcases_out,
        "benchmarks": {
            "total_matrices": total_sparse + total_dense,
            "sparse_Rmax_total": total_sparse,
            "dense_Q_total": total_dense,
            "sparse_by_n": sparse_summary,
            "dense_by_n": dense_summary,
            "aggregate_totals": {
                "all_exact_zero_float_passed": True,
                "hilbert_kleene_column_identity_verified": total_sparse + total_dense,
                "hilbert_ceiling_sharp_and_nonexp_verified": total_dense,
                "trace_and_newton_charpoly_verified": total_sparse + total_dense,
                "s_inf_ne_acrit_sparse": total_s_inf_ne_acrit_sparse,
                "s_inf_ne_acrit_dense": total_s_inf_ne_acrit_dense,
                "edge_thresholds_verified": total_edge_thresholds,
                "dir_deriv_exact_zero_residual_verified": total_dir_deriv,
                "assignment_cycle_full_perm_verified": total_assignments,
                "critical_cycle_covers_sparse": total_covers_sparse,
                "critical_cycle_covers_dense": total_covers_dense,
                "maslov_b2_exact_verified": total_maslov,
            },
        },
    }

    canonical = json.dumps(report, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(canonical).hexdigest()
    report["report_sha256_canonical"] = digest

    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    return report


def main() -> int:
    repo_root = Path(__file__).resolve().parent.parent
    out_path = repo_root.joinpath("verification_report.json")
    rep = run_all_verifications(out_path)
    agg = rep["benchmarks"]["aggregate_totals"]
    print(f"AST self-audit: {rep['ast_self_audit']['ast_nodes_inspected']} nodes, "
          f"{rep['ast_self_audit']['violation_count']} violations -> PASSED")
    print(f"Benchmarks: {rep['benchmarks']['sparse_Rmax_total']} sparse R_max + "
          f"{rep['benchmarks']['dense_Q_total']} dense Q = {rep['benchmarks']['total_matrices']} matrices (100% EXACT PASS)")
    print(f"S_inf != A_crit with identical charpoly: sparse={agg['s_inf_ne_acrit_sparse']}, "
          f"dense={agg['s_inf_ne_acrit_dense']}")
    print(f"Single-edge thresholds verified: {agg['edge_thresholds_verified']} (0 failures)")
    print(f"Directional derivative exact 0-residual verified: {agg['dir_deriv_exact_zero_residual_verified']}")
    print(f"Full-permutation assignment-cycle verified (n<=6): {agg['assignment_cycle_full_perm_verified']}")
    print(f"Exact Maslov B=2 sandwiches verified: {agg['maslov_b2_exact_verified']}")
    print(f"Canonical report SHA-256: {rep['report_sha256_canonical']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
