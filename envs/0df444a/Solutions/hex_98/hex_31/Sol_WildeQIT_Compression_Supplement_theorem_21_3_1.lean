-- Prove2me | solution 1 for WildeQIT.Compression.Supplement.theorem_21_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:03:50.521157+00:00
-- url     : https://prove2.me/submissions/deef4ce8-05e1-48ad-bedf-4bd42c0d950e

import Theorems.hex_79.hex_3c.Thm_WildeQIT_EADamping_isAchievableEARate_le_channelMutualInfo
import Theorems.hex_e7.hex_3b.Thm_WildeQIT_EADamping_pureInput_mutualInfo_isAchievableEARate
import Mathlib
import Definitions.hex_8f.hex_5a.Def_WildeQIT_EADamping_IsAchievableEARate
import Definitions.hex_e4.hex_13.Def_WildeQIT_EADamping_channelMutualInfo
/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 21.3.1, p. 593.
-/

namespace WildeQIT.Compression.Supplement

/-- **Theorem 21.3.1 (Bennett–Shor–Smolin–Thapliyal)** (Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, p. 593, (21.28)): "The
entanglement-assisted classical capacity of a quantum channel is equal to the channel's mutual
information: `C_EA(N) = I(N)`, where the mutual information `I(N)` of a channel `N` is defined as
`I(N) ≡ max_{φ_AA′} I(A;B)_ρ`, `ρ_AB ≡ N_{A′→B}(φ_AA′)`, and `φ_AA′` is a pure bipartite state."

Formalization Note: `C_EA(N)` is the supremum of the rates of the published
`WildeQIT.EADamping.IsAchievableEARate` (§21.1, maximal error (21.8), shared pure entanglement of
any form and dimension); "`C_EA(N) = I(N)`" is stated as `IsLUB`: `I(N)` is the least upper bound
of the set of achievable rates. `I(N)` is the published `WildeQIT.EADamping.channelMutualInfo`
(supremum over pure inputs with a reference of any finite dimension). The input space is
nonempty (a Hilbert space of positive dimension). -/
theorem _root_.solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] (N : QChannel a b) :
    IsLUB {C : ℝ | WildeQIT.EADamping.IsAchievableEARate N C}
      (WildeQIT.EADamping.channelMutualInfo N) := by
  classical
  let i : a := Classical.arbitrary a
  let v : EuclideanSpace ℂ (Fin 1 × a) := EuclideanSpace.single (0,i) 1
  have hv : ‖v‖ = 1 := by simp [v]
  letI : Nonempty (WildeQIT.Degradable.PureInput a) := ⟨⟨1,v,hv⟩⟩
  constructor
  · intro C hC
    exact WildeQIT.EADamping.isAchievableEARate_le_channelMutualInfo N C hC
  · intro B hB
    apply ciSup_le
    intro φ
    exact hB (WildeQIT.EADamping.pureInput_mutualInfo_isAchievableEARate N φ)

end WildeQIT.Compression.Supplement
