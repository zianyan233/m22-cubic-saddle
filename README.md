# A cubic saddle at the 77-point M22 code

[Zenodo DOI](https://doi.org/10.5281/zenodo.25741925)

**Independent preprint · 2026-12-29** · [Yuanhongde Wang](https://orcid.org/0009-0002-0915-1481) · [Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)

[Cohn–Kumar, JAMS 20 (2007), p. 107](https://arxiv.org/pdf/math/0607446#page=9). Another proof of the known negative answer for the 77-point Higman–Sims kissing configuration. For the cubic potential (4−r)³ in squared distance, the Hessian is positive semidefinite with nullity 385 modulo rotations, yet each negative-inner-product edge yields third-order descent. A separate rational code gives a global witness. Unlike the logarithmic comparison in [Cohn–de Laat–Leijenhorst, §1.4](https://arxiv.org/pdf/2403.16874v2#page=9), the local proof uses an extremal projection in edge space. No claim about the 105- or 336-point cases.

[Cohn–Kumar，JAMS 20 (2007)，第107页](https://arxiv.org/pdf/math/0607446#page=9)。Higman–Sims 码的 77 点接触层不具普适最优性，本文为已知否定结论的另一证明。平方弦距势 (4−r)³ 的 Hessian 半正定，除去旋转后核维数为 385，但每条负内积边都给出三阶下降。与 [Cohn–de Laat–Leijenhorst §1.4](https://arxiv.org/pdf/2403.16874v2#page=9) 的对数能比较不同，局部证明用边空间极值投影。另有有理坐标全局反例。不涉及 105 或 336 点情形。

## Verification

Lean 4.36.0 and Mathlib, 13 axiom reports. M22.answer proves the rational energy counterexample for every unit configuration with the given two-shell profile, including complete monotonicity and distinctness. The profile identification uses published data. Only scalar steps of the local saddle proof are formalized. Run sh verify.sh with compiled dependencies on LEAN_PATH.

[Lean source](Key.lean) · [Reproduction log](VERIFICATION.txt). The manuscript is not an end-to-end Lean proof. This AI-assisted preprint has not been peer reviewed. The venues cited below are sources of the questions, not publication venues for this work. No priority claim is made.

## Problem sources and related work

- [Cohn and Kumar · JAMS 20 (2007), 99–148, §1 p. 107, unnumbered 77-point question](https://arxiv.org/pdf/math/0607446#page=9)
- [Cohn and Kumar · original publication](https://doi.org/10.1090/S0894-0347-06-00546-7)
- [Cohn, de Laat and Leijenhorst · known negative answer, §1.4 p. 9](https://arxiv.org/pdf/2403.16874v2#page=9)
- [Bajnok · Constructions of spherical 3-designs](https://arxiv.org/abs/2404.15544)

## Reproduce

Use the pinned Lean toolchain via elan, Python 3.10+ for any finite tests, and Tectonic for the PDF.

```sh
lake update
lake exe cache get
sh verify.sh
tectonic --untrusted paper/main.tex
```

## Citation and rights

See [citation metadata](CITATION.cff) and the [license](LICENSE). Copyright © 2026 Yuanhongde Wang. All rights reserved.
