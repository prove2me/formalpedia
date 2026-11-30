-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.sum_vec_gen_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:02:28.621084+00:00
-- url     : https://prove2.me/submissions/8e02f79e-ef15-470d-a247-fcf08e920f13

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Theorems.hex_30.hex_eb.Thm_GlobalTheory_Chamber_DampedCone_sum_vec_inner_wt_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
variable {P S R : Finset (SV k)}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution (h : IsPar P) (hSP : S ⊆ P) : ∀ i, 0 < ⟪∑ v ∈ P, vec v, gen P S R i⟫_ℝ := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · exact sum_vec_inner_wt_pos h hSP hu
  · exact sum_vec_inner_wt_pos h ((erase_subset _ _).trans hSP) (mem_sdiff.2 ⟨hSP (mem_sdiff.1 hu).1, by simp⟩)
end GlobalTheory.Chamber.DampedCone
