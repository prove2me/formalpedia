-- Prove2me | solution 1 for GlobalTheory.IdemCompare.exists_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:59:03.108678+00:00
-- url     : https://prove2.me/submissions/1f36c36c-dcbd-46d3-99e8-079986c08f14

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
omit [NumberField E]
namespace GlobalTheory.IdemCompare
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} {Q : Ideal (𝓞 E)}
    (h : w.asIdeal ⊔ Q = ⊤) : ∃ s ∈ Q, s ∉ w.asIdeal := by
  by_contra hh
  push Not at hh
  exact w.isPrime.ne_top (by rw [← h]; exact (sup_eq_left.2 hh).symm)
end GlobalTheory.IdemCompare
