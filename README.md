# Paper 143 — Sharp Flag-Channel Spectra, Dyadic Rational Witnesses, Analytic Even-$n$ Bound Magic, Depolarizing Magic-Breaking, and the Anticommuting-Triple Outer Spectrahedron

**Author:** Lluis Eriksson (`ORCID: 0009-0006-7494-9040`)  
**License:** MIT (code, Lean proofs, certificates) / CC-BY-4.0 (manuscript)

## Overview

Extending Kitzinger, Eisert, and Kunjwal's breakthrough proof of bound magic in multi-qubit systems (`arXiv:2611.34872v1`), this repository proves and machine-checks four structural and quantitative results backed by **20 constructive Lean 4.36.0 theorems** (zero external imports, zero `sorry`, zero `grind`, zero `Classical.choice`, zero warnings), **16 AST-audited zero-float exact-rational SHA-256 certificates**, and **56 adversarial pytest checks**:

1. **Flag-Channel Spectrum Correction, Odd/Even Stabilizer Threshold & Dyadic Rational Bound-Magic Witness:** Corrects the p. 8 flag-set cardinality to $|\mathcal{P}_{\mathrm{flag}}^{(n)}| = (2^n - 1)(2^{n-1} - 1)$ (exact gap $(2^{n-1}-1)^2$), proves $\alpha_{\max}(n) = \frac{3}{2\sqrt{2}}$ (odd $n$) vs. $1$ (even $n$) via $\mathbb{Z}[i]$ Gauss-sum norm factorization, gives an explicit integer-coefficient Pauli witness $\widetilde{W}_n$, and constructs an explicit dyadic-rational pure state $|\psi_3\rangle = \frac{1}{4}(3, 1, 1, 1, 1, 1, 1, 1)^T$ whose PPT output $\mathcal{F}_3(|\psi_3\rangle\langle\psi_3|) \in \mathcal{B}_3(\mathbb{Q}) \setminus \mathrm{STAB}_3$ is certified purely in $\mathbb{Q}$ with $\mathrm{Tr} = -\frac{1}{128}$ (and $-\frac{11}{736}$ at $a = 4$).
2. **Analytic Even-$n$ Bound Magic & 1-Uniformity for All Even $n \ge 4$:** Constructs the two-orbit self-transpose $\mathrm{PPT}_n$ Pauli channel $\mathcal{G}_n$ with exact eigenvalues $(1, \frac{1}{2^{n-1}-2}, \frac{1}{2^{n-1}}, 0)$ across five orbits, proving analytically that $\rho_B^{\mathrm{even}}(n) \in \mathcal{B}_n \setminus \mathrm{STAB}_n$ for every even $n \ge 4$ with every single-qubit reduced state equal to $I/2$.
3. **Exact $n$-Qubit Depolarizing $\mathrm{PPT}_n$ Threshold, Proof of Conjecture 4 on Depolarizing Channels & Parseval Inequality:** Proves $\mathcal{D}_\lambda \in \mathrm{PPT}_n \iff -\frac{1}{4^n - 1} \le \lambda \le \frac{1}{2^n + 1}$, proves Conjecture 4 on the entire $n$-qubit depolarizing family via the stabilizer 2-design at $\lambda = \frac{1}{2^n+1}$ and the $\ell_1$-Pauli stabilizer simplex on $[-\frac{1}{4^n-1}, 0]$, and establishes $\sum_{\theta_a=+1}\lambda_a^2 \ge \sum_{\theta_a=-1}\lambda_a^2$ for every $\mathcal{E} \in \mathrm{PPT}_n$.
4. **Universal Anticommuting-Triple Outer Spectrahedron $\mathcal{O}_n \supseteq \mathcal{B}_n$ & Quantitative Distillation Ceilings:** Proves the multi-qubit Ruskai inequality $|\lambda_a| + |\lambda_b| + |\lambda_c| \le 1$ for all $T(n) = \frac{(4^n-1)4^n}{12}$ anticommuting triples, proves tensor/Clifford/partial-trace closure of $\mathcal{O}_n \supseteq \mathcal{B}_n$, and strengthens Corollary 3 with explicit ceilings $\mathrm{Tr}(B_{\mathrm{CHSH}}\tau) \le 2$, $\max_{\tau\in\mathcal{B}_2}\langle\Psi_+|\tau|\Psi_+\rangle = \frac{1}{2}(1 + \frac{1}{\sqrt{2}})$, $\langle T|\tau|T\rangle \le \frac{1}{2}(1 + \frac{1}{\sqrt{3}})$, and $\langle H|\tau|H\rangle \le \frac{1}{2}(1 + \frac{1}{\sqrt{2}})$.

## Verification Commands & Manifest

```bash
lean -DwarningAsError=true lean/BoundMagicBarriers.lean
python verification/verify_bound_magic.py
pytest -q tests/test_adversarial.py
```

- **Zero-Float Certificate Manifest SHA-256:** `31dd939c333892dd448386f33fbbb4280a48a1d9c62bd7d1abad860b7d605a02`
