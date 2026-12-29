# leaky-plane-wave-trapping
An affirmative solution to the Exner–Kondej–Lotoreichik trapping problem for locally deformed planes at every attractive coupling, with quantitative binding energy bounds, exponential localization, and Lean 4 verification of selected lemmas.

# Bound States on Locally Deformed Planes at Every Attractive Coupling

An affirmative solution to the Exner–Kondej–Lotoreichik problem through conformal geometry, spectral theory, and variational analysis.

## Abstract

This paper proves that every nonzero compactly supported C² graph deformation of a plane in three-dimensional Euclidean space supports a bound state for every attractive surface δ-interaction.

The proof uses global conformal coordinates, Yukawa kernel comparisons, chord-to-arclength inequalities, exact line-averaging identities, and logarithmic cutoffs.

The result also extends to embedded topological planes with overhangs that coincide with a plane outside a compact set.

## Main Theorem

For every nonzero real compactly supported C² deformation and every positive coupling strength α and deformation parameter β,

$$
\inf\sigma(H_{\alpha,\beta})
<
-\frac{\alpha^2}{4}
=
\inf\sigma_{\mathrm{ess}}(H_{\alpha,\beta}).
$$

Consequently, the discrete spectrum is nonempty.

## Mathematical Contributions

- Resolution of the Exner–Kondej–Lotoreichik graph-deformation existence problem.
- Wave trapping at arbitrarily weak attractive coupling.
- Explicit positive lower bounds on binding energy.
- Exponential spatial localization of bound states.
- Extension to embedded planar surfaces with overhangs.
- Conformal variational comparison through exact line-averaging identities.

## Repository Contents

| File | Description |
|---|---|
| `LeakyPlane.pdf` | Academic research paper |
| `LeakyPlane.tex` | Complete LaTeX source |
| `LeakyPlane.lean` | Lean 4 formal verification |

## Formal Verification

The accompanying Lean 4 file contains five kernel-verified mathematical lemmas, with zero proof placeholders and zero additional logical axioms.

The complete analytical argument is presented in the manuscript. Lean verification covers selected mathematical steps rather than the entire spectral PDE proof.

## Research Scope

The theorem resolves the existence question for compactly supported graph deformations at every attractive coupling strength. It also covers embedded topological planes with exactly planar ends.

The broader problem of arbitrary asymptotically flat surfaces remains outside the scope of this paper.

## References

- P. Exner, *Leaky Quantum Graphs: A Review* (2008). https://arxiv.org/abs/0710.5903
- P. Exner, S. Kondej and V. Lotoreichik, *Asymptotics of the Bound State Induced by δ-Interaction Supported on a Weakly Deformed Plane* (2018). https://arxiv.org/abs/1703.10854
- D. Krejčiřík and J. Kříž, *Bound States in Soft Quantum Layers* (2024).
- *Planar Hot Spots Without Boundary Regularity*, Revision 3.

## License

Apache License 2.0.
