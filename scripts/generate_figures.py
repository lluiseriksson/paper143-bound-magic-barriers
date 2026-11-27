"""Generate 3 publication-grade 300-DPI figures for Paper 143."""
from __future__ import annotations

import math
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 10.5,
    "legend.fontsize": 9.0,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): Flag-set cardinality correction (Theorem 2.1)
    ns = np.arange(2, 9)
    true_cnt = (2**ns - 1) * (2**(ns - 1) - 1)
    typo_cnt = (2**(ns - 1)) * (2**(ns - 1) - 1)
    ax1.semilogy(ns, true_cnt, "o-", color="#1b4f72", lw=2.2, ms=6,
                 label=r"Exact $|\mathcal{P}_{\mathrm{flag}}^{(n)}| = (2^n-1)(2^{n-1}-1)$ (Thm. 2.1)")
    ax1.semilogy(ns, typo_cnt, "s--", color="#c0392b", lw=2.0, ms=5.5,
                 label=r"Kitzinger et al. p. 8 formula $2^{n-1}(2^{n-1}-1)$")
    ax1.fill_between(ns, typo_cnt, true_cnt, color="#aed6f1", alpha=0.35,
                     label=r"Exact gap $(2^{n-1}-1)^2$")
    ax1.annotate("n=3: 21 vs. 12", xy=(3, 21), xytext=(3.4, 8),
                 arrowprops=dict(arrowstyle="->", color="#1b4f72", lw=1.1),
                 fontsize=9.2, color="#1b4f72", fontweight="bold")
    ax1.set_xlabel("Number of qubits $n$")
    ax1.set_ylabel("Flag Pauli count (log scale)")
    ax1.set_title("(a) Exact Flag-Pauli Cardinality Correction")
    ax1.set_xticks(ns)
    ax1.grid(True, which="both", ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Dyadic & integer rational bound-magic witness curve Q(a)/(32*(a^2+7))
    a_cont = np.linspace(1.0, 7.0, 400)
    tr_cont = (5 * a_cont**2 - 42 * a_cont + 77) / (32 * (a_cont**2 + 7))
    a_int = np.arange(1, 8)
    tr_int = (5 * a_int**2 - 42 * a_int + 77) / (32 * (a_int**2 + 7))
    ax2.axhline(0.0, color="#2c3e50", lw=1.2, ls="--", label="Stabilizer bound (0)")
    ax2.plot(a_cont, tr_cont, "-", color="#1f618d", lw=2.2,
             label=r"$\mathrm{Tr}(\mathcal{F}_3(|\psi_a\rangle\langle\psi_a|) W_3)$ (Thm. 2.1)")
    neg_mask = tr_int < 0
    pos_mask = ~neg_mask
    ax2.scatter(a_int[pos_mask], tr_int[pos_mask], color="#7f8c8d", s=45, zorder=4, label="Integer $a$ (non-witnessed)")
    ax2.scatter(a_int[neg_mask], tr_int[neg_mask], color="#c0392b", s=65, zorder=5,
                label=r"Rational $\mathcal{B}_3(\mathbb{Q})\setminus\mathrm{STAB}_3$ ($a\in\{3,4,5\}$)")
    ax2.annotate(r"Dyadic $a=3$: $-\frac{1}{128}$", xy=(3, -1/128), xytext=(1.35, -0.022),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=9.0, color="#c0392b", fontweight="bold")
    ax2.annotate(r"$a=4$: $-\frac{11}{736}$", xy=(4, -11/736), xytext=(4.6, -0.023),
                 arrowprops=dict(arrowstyle="->", color="#c0392b", lw=1.1),
                 fontsize=9.0, color="#c0392b", fontweight="bold")
    ax2.set_xlabel(r"Amplitude parameter $a$ in $|\psi_a\rangle \propto (a,1,\dots,1)^T$")
    ax2.set_ylabel(r"Witness expectation $\mathrm{Tr}(\mathcal{F}_3(\omega_a) W_3)$")
    ax2.set_title("(b) Exact Rational Bound-Magic Witness Window")
    ax2.set_ylim(-0.028, 0.175)
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig1_flag_correction_and_dyadic_witness.png")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): Two-orbit G_n eigenvalues for even n = 4..14 (Theorem 3.1)
    ns = np.array([4, 6, 8, 10, 12, 14])
    lam_plus = 1.0 / (2.0**(ns - 1) - 2.0)
    lam_minus = 1.0 / (2.0**(ns - 1))
    ov_lb = 1.0 / (2.0**ns)
    ax1.semilogy(ns, lam_plus, "o-", color="#1b4f72", lw=2.2, ms=6,
                 label=r"$\lambda_+ = (2^{n-1}-2)^{-1}$ on $\mathcal{P}^+$ (Thm. 3.1)")
    ax1.semilogy(ns, lam_minus, "s--", color="#117a65", lw=2.0, ms=5.5,
                 label=r"$\lambda_- = 2^{-(n-1)}$ on $\mathcal{P}^-$")
    ax1.semilogy(ns, ov_lb, "^:", color="#8e44ad", lw=2.0, ms=6,
                 label=r"Kernel gap $\langle\phi_+^{\mathrm{even}}|\rho_B^{\mathrm{even}}(n)|\phi_+^{\mathrm{even}}\rangle \geq 2^{-n}$")
    ax1.set_xlabel("Even qubit number $n$")
    ax1.set_ylabel("Eigenvalue / overlap scale (log scale)")
    ax1.set_title(r"(a) Two-Orbit $\mathrm{PPT}_n$ Channel $\mathcal{G}_n$ Spectrum (Even $n \geq 4$)")
    ax1.set_xticks(ns)
    ax1.grid(True, which="both", ls=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Panel (b): Depolarizing PPT_n / Magic-Breaking Window (Theorem 4.1)
    ns_d = np.arange(1, 8)
    lam_hi = 1.0 / (2.0**ns_d + 1.0)
    lam_lo = -1.0 / (4.0**ns_d - 1.0)
    ax2.axhline(0.0, color="#7f8c8d", lw=0.9, ls=":")
    ax2.plot(ns_d, lam_hi, "o-", color="#1b4f72", lw=2.2, ms=6,
             label=r"Upper $\mathrm{PPT}_n$ / 2-design endpoint $\frac{1}{2^n+1}$ (Thm. 4.1)")
    ax2.plot(ns_d, lam_lo, "s-", color="#c0392b", lw=2.2, ms=6,
             label=r"Lower $\mathrm{PPT}_n$ / $\ell_1$-simplex endpoint $-\frac{1}{4^n-1}$")
    ax2.fill_between(ns_d, lam_lo, lam_hi, color="#d4efdf", alpha=0.6,
                     label=r"Proved magic-breaking region (Conjecture 4)")
    ax2.set_xlabel("Number of qubits $n$")
    ax2.set_ylabel(r"Depolarizing parameter $\lambda$")
    ax2.set_title(r"(b) Exact $\mathrm{PPT}_n$ & Magic-Breaking Interval for $\mathcal{D}_\lambda$")
    ax2.set_xticks(ns_d)
    ax2.set_ylim(-0.38, 0.38)
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig2_even_n_spectrum_and_depolarizing_conjecture4.png")
    plt.close(fig)


def make_fig3() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.3))

    # Panel (a): Number of anticommuting-triple octahedral facets T(n) = (4^n-1)4^n / 12
    ns = np.arange(1, 8)
    triples = (4**ns - 1) * (4**ns) // 12
    ax1.semilogy(ns, triples, "o-", color="#1b4f72", lw=2.2, ms=6.5,
                 label=r"$T(n) = \frac{(4^n-1)4^n}{12}$ triples defining $\mathcal{O}_n$ (Thm. 5.1)")
    for n_val, t_val in [(1, 1), (2, 20), (3, 336), (4, 5440)]:
        ax1.annotate(f"{t_val}", xy=(n_val, t_val), xytext=(0, 8), textcoords="offset points",
                     ha="center", fontsize=8.8, color="#1b4f72", fontweight="bold")
    ax1.set_xlabel("Number of qubits $n$")
    ax1.set_ylabel("Anticommuting triples $T(n)$ (log scale)")
    ax1.set_title(r"(a) Octahedral Triple Count of Outer Spectrahedron $\mathcal{O}_n \supseteq \mathcal{B}_n$")
    ax1.set_xticks(ns)
    ax1.set_ylim(0.5, 5e8)
    ax1.grid(True, which="both", ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel (b): Quantitative Distillation Fidelity Ceilings (Theorem 5.1)
    targets = [r"$|T\rangle$ (1-qubit)", r"$|H\rangle$ (1-qubit)", r"$|\Psi_+\rangle$ (2-qubit CHSH)"]
    ceilings = [0.5 * (1 + 1 / math.sqrt(3)), 0.5 * (1 + 1 / math.sqrt(2)), 0.5 * (1 + 1 / math.sqrt(2))]
    gaps = [1.0 - c for c in ceilings]
    x = np.arange(len(targets))
    w = 0.52
    ax2.bar(x, ceilings, width=w, color=["#1b4f72", "#117a65", "#7d3c98"], alpha=0.88,
            label=r"Exact ceiling $\max_{\tau\in\mathcal{B}_k}\langle\psi|\tau|\psi\rangle$ (Thm. 5.1)")
    ax2.bar(x, gaps, bottom=ceilings, width=w, color="#f5b7b1", hatch="//", edgecolor="#c0392b",
            label="Unreachable distillation gap (bounded away from 1)")
    ax2.axhline(1.0, color="#c0392b", ls="--", lw=1.2)
    for i, c in enumerate(ceilings):
        ax2.text(i, c - 0.06, f"{c:.4f}", ha="center", va="top", color="white", fontweight="bold", fontsize=9.5)
        ax2.text(i, c + gaps[i]/2, f"gap {gaps[i]:.3f}", ha="center", va="center", color="#922b21", fontweight="bold", fontsize=8.5)
    ax2.set_xticks(x)
    ax2.set_xticklabels(targets)
    ax2.set_ylabel("Maximum achievable target fidelity")
    ax2.set_title(r"(b) Quantitative Distillation Ceilings from $\mathcal{B}_n \subseteq \mathcal{O}_n$")
    ax2.set_ylim(0.0, 1.32)
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper center", frameon=True, framealpha=0.95)

    fig.tight_layout(pad=1.3)
    fig.savefig(FIG_DIR / "fig3_outer_polytope_and_distillation_ceilings.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", FIG_DIR)
