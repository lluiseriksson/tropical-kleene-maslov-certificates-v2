#!/usr/bin/env python3
"""Generate publication-grade 4-panel 300 DPI certificate figure for ARR-2026-33RNAF4XQY9CXVXA v2."""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

from verify_tropical_v2 import karp_max_cycle_mean, showcase_matrices  # noqa: E402


def parse_frac(s: str) -> float:
    return float(Fraction(s))


def main() -> int:
    rep_path = REPO_ROOT / "verification_report.json"
    rep = json.loads(rep_path.read_text(encoding="utf-8"))
    out_path = REPO_ROOT / "paper" / "fig1_tropical_v2_certificates.png"
    out_path.parent.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, axes = plt.subplots(2, 2, figsize=(12.4, 9.0), dpi=300)
    fig.subplots_adjust(left=0.065, right=0.975, top=0.925, bottom=0.075, wspace=0.28, hspace=0.33)
    fig.suptitle(
        "ARR-2026-33RNAF4XQY9CXVXA v2 — Exact Tropical Kleene Metric, Thresholds, Maslov Sandwiches & 240-Matrix Audit",
        fontsize=11.8,
        fontweight="bold",
        y=0.975,
    )

    # ------------------------------------------------------------------
    # Panel (a): Exact Kleene-Star Quotient Metric d_A heatmap on M6_A
    # ------------------------------------------------------------------
    ax = axes[0, 0]
    m6a_rep = rep["showcases_6x6"]["M6_A_sparse_dual_scc_bridge"]
    dA_mat = np.array([[parse_frac(x) for x in row] for row in m6a_rep["dA_matrix"]], dtype=float)
    im = ax.imshow(dA_mat, cmap="YlGnBu", interpolation="nearest", vmin=0, vmax=max(1.0, float(dA_mat.max())))
    for i in range(6):
        for j in range(6):
            val = m6a_rep["dA_matrix"][i][j]
            color = "white" if dA_mat[i, j] > 0.58 * dA_mat.max() else "#111111"
            ax.text(j, i, val, ha="center", va="center", color=color, fontsize=9.0, fontweight="bold")
    # Highlight the two zero-distance critical SCC blocks {0,1} and {2,3,4}
    rect1 = plt.Rectangle((-0.5, -0.5), 2, 2, fill=False, edgecolor="#d62728", linewidth=2.0)
    rect2 = plt.Rectangle((1.5, 1.5), 3, 3, fill=False, edgecolor="#d62728", linewidth=2.0)
    ax.add_patch(rect1)
    ax.add_patch(rect2)
    ax.set_xticks(range(6))
    ax.set_yticks(range(6))
    ax.set_xticklabels([f"v{i}" for i in range(6)])
    ax.set_yticklabels([f"v{i}" for i in range(6)])
    ax.set_title("(a) Kleene Metric $d_A(i,j)=\\|(\\bar{A}^*)_{\\cdot,i}-(\\bar{A}^*)_{\\cdot,j}\\|_H$ ($M_{6,A}$)")
    ax.set_xlabel("Red boxes: critical SCCs $\\{v_0,v_1\\}, \\{v_2,v_3,v_4\\}$ ($d_A=0$); $(v_4,v_5),(v_5,v_0)$ tight non-critical", fontsize=8.4)
    cb = fig.colorbar(im, ax=ax, fraction=0.046, pad=0.04)
    cb.set_label("$d_A(i,j)$", fontsize=8.5)

    # ------------------------------------------------------------------
    # Panel (b): Exact Single-Edge Threshold Phase Transitions on M6_A
    # ------------------------------------------------------------------
    ax = axes[0, 1]
    showcases = showcase_matrices()
    M6_A = showcases["M6_A_sparse_dual_scc_bridge"]["matrix"]
    mu_A = float(karp_max_cycle_mean(M6_A))
    deltas_q = [Fraction(k, 4) for k in range(0, 29)]  # 0 to 7 in steps of 1/4
    deltas_f = [float(d) for d in deltas_q]

    edge_specs = [
        ((0, 1), "Critical edge $(v_0,v_1)$: $\\delta^*=0$, slope $1/2$", "#d62728", "-"),
        ((4, 5), "Non-critical edge $(v_4,v_5)$: $\\delta^*_{45}=2$, slope $1/6$", "#2ca02c", "-."),
        ((5, 5), "Self-loop $(v_5,v_5)$: $\\delta^*_{55}=\\mu-A_{55}=3$, slope $1$", "#1f77b4", "--"),
    ]
    for (u_e, v_e), label, col, ls in edge_specs:
        ys = []
        for d in deltas_q:
            A_mod = [list(row) for row in M6_A]
            A_mod[u_e][v_e] = A_mod[u_e][v_e] + d
            ys.append(float(karp_max_cycle_mean(A_mod)))
        ax.plot(deltas_f, ys, label=label, color=col, linestyle=ls, linewidth=2.0)

    ax.axvline(0.0, color="#d62728", linestyle=":", linewidth=1.1, alpha=0.75)
    ax.axvline(2.0, color="#2ca02c", linestyle=":", linewidth=1.2, alpha=0.8)
    ax.axvline(3.0, color="#1f77b4", linestyle=":", linewidth=1.2, alpha=0.8)
    ax.axhline(mu_A, color="#555555", linestyle=":", linewidth=1.0, alpha=0.6)
    ax.set_xlim(-0.15, 7.1)
    ax.set_ylim(mu_A - 0.25, 6.2)
    ax.set_xlabel("Additive edge perturbation $\\delta$")
    ax.set_ylabel("Exact cycle mean $\\mu(M_{6,A} + \\delta e_u e_v^\\top)$")
    ax.set_title("(b) Exact Single-Edge Kleene Thresholds (Off-Diagonal & Self-Loop)")
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="upper left", frameon=True, framealpha=0.92)

    # ------------------------------------------------------------------
    # Panel (c): Non-Asymptotic Maslov Dequantization Sandwiches (k=6)
    # ------------------------------------------------------------------
    ax = axes[1, 0]
    M6_B = showcases["M6_B_dense_critical_cover"]["matrix"]
    betas = np.linspace(0.5, 5.5, 45)
    k_pow = 6  # common multiple of critical cycle lengths 2 and 3
    n_dim = 6

    def maslov_trace_est(mat: list[list[Fraction | None]], beta: float, k: int) -> float:
        M = np.zeros((n_dim, n_dim), dtype=float)
        for i in range(n_dim):
            for j in range(n_dim):
                if mat[i][j] is not None:
                    M[i, j] = math.exp(beta * float(mat[i][j]))
        # Shift by max entry to avoid overflow cleanly
        mu_ref = float(karp_max_cycle_mean(mat))
        Ms = np.zeros((n_dim, n_dim), dtype=float)
        for i in range(n_dim):
            for j in range(n_dim):
                if mat[i][j] is not None:
                    Ms[i, j] = math.exp(beta * (float(mat[i][j]) - mu_ref))
        Mk = np.linalg.matrix_power(Ms, k)
        tr = float(np.trace(Mk))
        return mu_ref + math.log(tr) / (k * beta)

    y_A = [maslov_trace_est(M6_A, b, k_pow) for b in betas]
    y_B = [maslov_trace_est(M6_B, b, k_pow) for b in betas]
    up_A = [2.0 + ((k_pow + 1) * math.log(n_dim)) / (k_pow * b) for b in betas]
    up_B = [3.0 + ((k_pow + 1) * math.log(n_dim)) / (k_pow * b) for b in betas]

    ax.fill_between(betas, 2.0, up_A, color="#1f77b4", alpha=0.14, label="$M_{6,A}$ sandwich $[\\mu_A, \\mu_A + \\frac{7\\ln 6}{6\\beta}]$")
    ax.plot(betas, y_A, color="#1f77b4", linewidth=2.0, label="$\\frac{1}{6\\beta}\\ln\\,\\mathrm{tr}(M_{\\beta}(M_{6,A})^6)$")
    ax.axhline(2.0, color="#1f77b4", linestyle="--", linewidth=1.1, alpha=0.8)

    ax.fill_between(betas, 3.0, up_B, color="#d62728", alpha=0.14, label="$M_{6,B}$ sandwich $[\\mu_B, \\mu_B + \\frac{7\\ln 6}{6\\beta}]$")
    ax.plot(betas, y_B, color="#d62728", linewidth=2.0, label="$\\frac{1}{6\\beta}\\ln\\,\\mathrm{tr}(M_{\\beta}(M_{6,B})^6)$")
    ax.axhline(3.0, color="#d62728", linestyle="--", linewidth=1.1, alpha=0.8)

    ax.set_xlabel("Inverse temperature $\\beta$")
    ax.set_ylabel("Rescaled log-trace $\\frac{1}{k\\beta}\\ln\\,\\mathrm{tr}(M_\\beta^k)$ ($k=6$)")
    ax.set_title("(c) Non-Asymptotic Maslov Dequantization Sandwiches ($M_{6,A}, M_{6,B}$)")
    ax.set_xlim(0.5, 5.5)
    ax.grid(True, linestyle=":", alpha=0.45)
    ax.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=7.6)

    # ------------------------------------------------------------------
    # Panel (d): Disaggregated 240-Matrix Exact Zero-Float Audit
    # ------------------------------------------------------------------
    ax = axes[1, 1]
    dims = [3, 4, 5, 6, 7, 8]
    x = np.arange(len(dims))
    w = 0.20
    sp_by_n = rep["benchmarks"]["sparse_by_n"]
    dn_by_n = rep["benchmarks"]["dense_by_n"]

    sp_pass = [sp_by_n[f"n={d}"]["count"] for d in dims]
    dn_pass = [dn_by_n[f"n={d}"]["count"] for d in dims]
    sp_sdiff = [sp_by_n[f"n={d}"]["s_inf_ne_acrit_same_charpoly"] for d in dims]
    dn_sdiff = [dn_by_n[f"n={d}"]["s_inf_ne_acrit_same_charpoly"] for d in dims]

    b1 = ax.bar(x - 1.5 * w, sp_pass, width=w, color="#1f77b4", label="Sparse $\\mathbb{R}_{\\max}^{n\\times n}$ exact pass (120/120)")
    b2 = ax.bar(x - 0.5 * w, sp_sdiff, width=w, color="#6baed6", label="Sparse $S_\\infty \\neq A_{\\mathrm{crit}}$ (111/120)")
    b3 = ax.bar(x + 0.5 * w, dn_pass, width=w, color="#ff7f0e", label="Dense $\\mathbb{Q}^{n\\times n}$ exact pass (120/120)")
    b4 = ax.bar(x + 1.5 * w, dn_sdiff, width=w, color="#fdae6b", label="Dense $S_\\infty \\neq A_{\\mathrm{crit}}$ (116/120)")

    for bars in (b1, b2, b3, b4):
        for bar in bars:
            h = bar.get_height()
            ax.text(bar.get_x() + bar.get_width() / 2.0, h + 0.35, f"{int(h)}", ha="center", va="bottom", fontsize=7.0)

    ax.set_xticks(x)
    ax.set_xticklabels([f"$n={d}$" for d in dims])
    ax.set_ylim(0, 29.5)
    ax.set_xlabel("Dimension $n$ (20 sparse + 20 dense per $n$; 0 float / 0 residual failures)")
    ax.set_ylabel("Certified instances (out of 20 per suite)")
    ax.set_title("(d) Disaggregated 240-Matrix Exact Zero-Float Audit & $S_\\infty \\neq A_{\\mathrm{crit}}$ Rate")
    ax.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.92, fontsize=7.2)

    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Saved 4-panel figure -> {out_path} ({out_path.stat().st_size} bytes)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
