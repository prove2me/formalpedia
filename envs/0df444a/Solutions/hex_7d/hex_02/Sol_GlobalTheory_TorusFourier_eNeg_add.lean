-- Prove2me | solution 1 for GlobalTheory.TorusFourier.eNeg_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:48:21.079804+00:00
-- url     : https://prove2.me/submissions/743698ef-8a21-4356-8f7e-a824bdd7f4b8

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
theorem _root_.solution (χ : W →ₗ[ℝ] ℝ) (a b : W) : eNeg χ (a + b) = eNeg χ a * eNeg χ b := by
  simp only [eNeg, map_add, ← Complex.exp_add]; congr 1; push_cast; ring
end GlobalTheory.TorusFourier
