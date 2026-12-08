-- Prove2me | solution 3 for GlobalTheory.TorusFourier.eNeg_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:49.993121+00:00
-- url     : https://prove2.me/submissions/ced3b817-5707-4e3d-9cab-05c1384f0f69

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold eNeg; first | rfl | ring | abel | norm_num | simp_all | grind)
