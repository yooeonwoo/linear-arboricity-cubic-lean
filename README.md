# Linear Arboricity of Cubic Graphs (Akiyama–Exoo–Harary 1981) in Lean 4

A complete, sorry-free Lean 4 / Mathlib formalization of the theorem of Akiyama, Exoo, and Harary (1981):

> Every finite nonempty 3-regular (cubic) simple graph has linear arboricity $\operatorname{la}(G) = 2$.

The statement matches `LinearArboricityConjecture.linear_arboricity_conjecture.variants.cubic` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/LinearArboricityConjecture.lean) verbatim.

## Proof Overview

In [`LinearArboricityCubic/Proof.lean`](LinearArboricityCubic/Proof.lean) (912 lines):

1. **Max-degree-2 bipartition**: For any finite subcubic graph ($\Delta(G) \le 3$), a max-cut 2-vertex-coloring yields a monochromatic matching $M$ and bipartite crossing subgraph $H$; Hall's marriage theorem on the degree-3 vertices of each side of $H$ produces a 2-edge-partition $(R, B)$ with $\Delta(R) \le 2$ and $\Delta(B) \le 2$.
2. **Acyclicity via component minimization**: Minimizing $|\pi_0(R)| + |\pi_0(B)|$ over all max-degree-2 bipartitions eliminates all monochromatic cycles: any monochromatic cycle contains three consecutive vertices of opposite-color degree $\le 1$, which cannot all lie in the same opposite-color component, so flipping a suitable cycle edge strictly decreases the total component count.
3. **Lower bound**: A nonempty 3-regular graph cannot be decomposed into $0$ or $1$ linear forests, yielding $\operatorname{la}(G) = 2$.

## Verification

- Toolchain: Lean `v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- Standard axioms only: `[propext, Classical.choice, Quot.sound]`
- Zero `sorry`, zero `native_decide`, verified with `lake build`, `lake env leanchecker Solution`, and Palomar Comparator.

## Reference

- J. Akiyama, G. Exoo, and F. Harary, *Covering and packing in graphs IV: Linear arboricity*, Networks **11**(1) (1981), 69–72. https://doi.org/10.1002/net.3230110108

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
