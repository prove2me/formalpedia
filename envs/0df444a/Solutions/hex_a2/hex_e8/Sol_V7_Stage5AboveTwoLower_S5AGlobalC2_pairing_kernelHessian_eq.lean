-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.pairing_kernelHessian_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:46:02.564173+00:00
-- url     : https://prove2.me/submissions/ed4423fb-61cd-4b9d-baf6-f3877619534d

import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_4e.hex_0d.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_QuadraticBound
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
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


section
set_option autoImplicit true
open scoped BigOperators
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity
private lemma pairing_powerDualityMap (r : ℝ) (x e : Point d) :
    (∑ i, e i * O3.Experimental.scalarJ r (x i)) =
      O3.pairing (O3.powerDualityMap r x) e := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [O3.powerDualityMap, O3.Experimental.scalarJ]
  ring
end V7.Stage5AboveTwoLower.S5AGlobalC2
end

set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ} {d : ℕ} (x e : Point d) :
    O3.pairing e (kernelHessian r theta x e) =
      (4 * theta * (2 * theta / r - 1) * r *
          O3.lpPower r x ^ (2 * theta / r - 2) *
          O3.pairing (O3.powerDualityMap r x) e ^ (2 : ℕ)) +
        (4 * theta * (r - 1) * O3.lpPower r x ^ (2 * theta / r - 1) *
          (∑ i, |x i| ^ (r - 2) * e i ^ (2 : ℕ))) := by
  rw [O3.pairing]
  simp only [kernelHessian_apply, kernelHessianCoord, add_apply, smul_apply,
    smul_eq_mul, ContinuousLinearMap.proj_apply, lpPowerFDeriv,
    pairingCLM_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [show
      (∑ i, e i *
        (4 * theta * O3.Experimental.scalarJ r (x i) *
          ((2 * theta / r - 1) * O3.lpPower r x ^ (2 * theta / r - 2) *
            (r * O3.pairing (O3.powerDualityMap r x) e)))) =
        (4 * theta * (2 * theta / r - 1) * r *
          O3.lpPower r x ^ (2 * theta / r - 2) *
          O3.pairing (O3.powerDualityMap r x) e) *
            (∑ i, e i * O3.Experimental.scalarJ r (x i)) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  rw [pairing_powerDualityMap]
  rw [show
      (∑ i, e i *
        (4 * theta * O3.lpPower r x ^ (2 * theta / r - 1) *
          ((r - 1) * |x i| ^ (r - 2) * e i))) =
        (4 * theta * (r - 1) * O3.lpPower r x ^ (2 * theta / r - 1)) *
          (∑ i, |x i| ^ (r - 2) * e i ^ (2 : ℕ)) by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring]
  ring
end V7.Stage5AboveTwoLower.S5AGlobalC2
