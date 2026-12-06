-- Prove2me | solution 1 for WildeQIT.Feedback.theorem_10_7_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:53:44.327717+00:00
-- url     : https://prove2.me/submissions/0e11bae2-47c2-4579-8da0-8c8136061cc9

import Theorems.hex_cf.hex_b5.Thm_WildeQIT_ShannonCapacity_theorem_10_7_2
import Definitions.hex_21.hex_5d.Def_WildeQIT_mutualInfo
import Definitions.hex_1f.hex_8c.Def_WildeQIT_IsMarkovChain
/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 10.7.2, p. 302.
-/

namespace WildeQIT.Feedback

/-- **Theorem 10.7.2 (Data-Processing Inequality).**
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 10.7.2, (10.56),
p. 302: if three random variables `X, Y, Z` form a Markov chain `X → Y → Z`, then
`I(X;Y) ≥ I(X;Z)`.

**Formalization Note.** The triple `(X, Y, Z)` is its joint distribution `p` on `α × β × γ`
(finite alphabets). The Markov chain is the published `IsMarkovChain`
(`p(x,y,z) p_Y(y) = p_{XY}(x,y) p_{YZ}(y,z)`, the division-free form of (10.55));
`I(X;Y)` and `I(X;Z)` are the published `mutualInfo` of the marginals `p_{XY}` and `p_{XZ}`, in
bits. The same statement is drafted in mission VI; it is restated here because drafts cannot
import drafts. -/
theorem _root_.solution {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (p : FinDist (α × β × γ)) (hp : p.IsMarkovChain) :
    mutualInfo p.margXZ ≤ mutualInfo p.margXY := by
  exact (_root_.WildeQIT.ShannonCapacity.theorem_10_7_2 p hp)

end WildeQIT.Feedback

