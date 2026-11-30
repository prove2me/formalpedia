-- Prove2me | solution 1 for GlobalTheory.TorusFourier.eNeg_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:23.698896+00:00
-- url     : https://prove2.me/submissions/edfca941-af52-4e45-a608-7d4934e727f8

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
theorem _root_.solution (χ ψ : W →ₗ[ℝ] ℝ) (a : W) : eNeg (χ + ψ) a = eNeg χ a * eNeg ψ a := by
  simp only [eNeg, LinearMap.add_apply, ← Complex.exp_add]; congr 1; push_cast; ring
end GlobalTheory.TorusFourier
