-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation.isCutoff_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:20:41.726395+00:00
-- url     : https://prove2.me/submissions/61f7e0df-84ed-4a05-9414-47bcca05ba1b

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_e6.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianInterpolation
import Theorems.hex_39.hex_20.Thm_GlobalTheory_HermFrame_IsHermFrame_sub
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_HermFrame_IsPosFrame_sub
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
variable {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
theorem _root_.solution : IsCutoff fun y => Real.smoothTransition (3 - y) ^ 2 := by
  have h : ContDiff ℝ ∞ fun y : ℝ => Real.smoothTransition (3 - y) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  refine ⟨(h.pow 2).contDiffOn, fun y _ => ⟨sq_nonneg _, ?_⟩, fun y hy => ?_, fun y hy => ?_, ?_⟩
  · exact pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  · rw [Real.smoothTransition.one_of_one_le (by linarith [hy.2]), one_pow]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; norm_num
  · simp only [Real.sqrt_sq (Real.smoothTransition.nonneg _)]
    exact h.contDiffOn
end GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
