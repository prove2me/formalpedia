-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.kernelHessian_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:48:49.868012+00:00
-- url     : https://prove2.me/submissions/721d7be0-b1b8-4897-b71e-17478ea846b9

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Theorems.hex_a2.hex_e8.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_pairing_kernelHessian_eq
import Theorems.hex_79.hex_e6.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelHessian_radial_nonpos
import Theorems.hex_fc.hex_db.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_weighted_diagonal_bound
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_7e.hex_b0.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_kernelHessian_zero
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r)
    {d : ℕ} (x e : Point d) :
    O3.pairing e (kernelHessian r theta x e) ≤
      4 * theta * (r - 1) * O3.lpNorm r x ^ (2 * theta - 2) *
        O3.lpNorm r e ^ (2 : ℕ) := by
  by_cases hx : x = 0
  · subst x
    rw [kernelHessian_zero hr htheta htr]
    simp [O3.pairing, O3.lpNorm_zero (by linarith : 0 < r),
      Real.zero_rpow (by linarith : 2 * theta - 2 ≠ 0)]
  · rw [pairing_kernelHessian_eq]
    have hradial := kernelHessian_radial_nonpos hr htheta htr x e
    have hdiag := weighted_diagonal_bound (theta := theta) hr x e hx
    have hcoef : 0 ≤ 4 * theta * (r - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hdiag hcoef]
end V7.Stage5AboveTwoLower.S5AGlobalC2
