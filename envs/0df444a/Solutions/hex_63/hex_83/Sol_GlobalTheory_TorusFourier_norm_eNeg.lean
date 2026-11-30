-- Prove2me | solution 1 for GlobalTheory.TorusFourier.norm_eNeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:46:54.803537+00:00
-- url     : https://prove2.me/submissions/67559e4f-77a5-4999-b038-46f81fc61578

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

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
theorem _root_.solution (χ : W →ₗ[ℝ] ℝ) (a : W) : ‖eNeg χ a‖ = 1 := by
  have : -(2 * Real.pi * I) * (χ a : ℂ) = ((-(2 * Real.pi * χ a) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [eNeg, this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.TorusFourier
