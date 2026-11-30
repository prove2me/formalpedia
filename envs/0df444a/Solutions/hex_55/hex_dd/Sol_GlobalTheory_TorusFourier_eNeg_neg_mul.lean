-- Prove2me | solution 1 for GlobalTheory.TorusFourier.eNeg_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:06.334968+00:00
-- url     : https://prove2.me/submissions/d3db2cc7-8294-44f6-b1d6-21112bf0ad86

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_4c.hex_16.Thm_GlobalTheory_TorusFourier_eNeg_add_left
import Theorems.hex_4a.hex_f3.Thm_GlobalTheory_TorusFourier_eNeg_zero_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (χ : W →ₗ[ℝ] ℝ) (a : W) : eNeg (-χ) a * eNeg χ a = 1 := by
  rw [← eNeg_add_left, neg_add_cancel, eNeg_zero_left]
end GlobalTheory.TorusFourier
