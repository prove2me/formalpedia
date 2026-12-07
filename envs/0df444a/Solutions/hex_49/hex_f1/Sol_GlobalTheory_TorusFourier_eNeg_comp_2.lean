-- Prove2me | solution 2 for GlobalTheory.TorusFourier.eNeg_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:39:13.727193+00:00
-- url     : https://prove2.me/submissions/ca9ed8b5-0097-40e3-95bf-68d5fa715735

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
theorem solution (χ : W →ₗ[ℝ] ℝ) (j : W₁ →ₗ[ℝ] W) (s : W₁) :
    eNeg (χ ∘ₗ j) s = eNeg χ (j s) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
