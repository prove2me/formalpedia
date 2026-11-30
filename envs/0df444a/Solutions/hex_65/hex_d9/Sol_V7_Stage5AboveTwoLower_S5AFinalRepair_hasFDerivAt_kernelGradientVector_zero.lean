-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AFinalRepair.hasFDerivAt_kernelGradientVector_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:44:50.597125+00:00
-- url     : https://prove2.me/submissions/1068e285-5cc4-47e2-a52f-7452bddecb23

import Definitions.hex_09.hex_e3.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_KernelAmbientHessian
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Mathlib.Analysis.InnerProductSpace.NormPow
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant
import Theorems.hex_9e.hex_47.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_kernelGradientVector_le
import Theorems.hex_d3.hex_1b.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_rpow_isLittleO_id
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open scoped BigOperators
open Asymptotics
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AFinalRepair
open S5ARepair
namespace V7.Stage5AboveTwoLower.S5AFinalRepair
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    HasFDerivAt (kernelGradientVector (d := d) r theta)
      (kernelHessian (d := d) r theta 0) 0 := by
  have ha : 1 < 2 * theta - 1 := by linarith
  have hzeroG : kernelGradientVector r theta (0 : Point d) = 0 := by
    have he : 2 * theta / r - 1 ≠ 0 := by
      have hr0 : 0 < r := by linarith
      rw [ne_eq, sub_eq_zero, div_eq_one_iff_eq (ne_of_gt hr0)]
      linarith
    simp [kernelGradientVector,
      O3.lpPower_zero (by linarith : r ≠ 0), Real.zero_rpow he]
  have hzeroH : kernelHessian r theta (0 : Point d) = 0 := by
    have he1 : 2 * theta / r - 1 ≠ 0 := by
      have hr0 : 0 < r := by linarith
      rw [ne_eq, sub_eq_zero, div_eq_one_iff_eq (ne_of_gt hr0)]
      linarith
    have he2 : r - 2 ≠ 0 := by linarith
    ext h i
    simp [kernelHessian, kernelHessianCoord, lpPowerFDeriv,
      pairingCLM, O3.lpPower_zero (by linarith : r ≠ 0),
      O3.Experimental.scalarJ, Real.zero_rpow he1, Real.zero_rpow he2]
  rw [hzeroH]
  have hbig :
      (kernelGradientVector (d := d) r theta) =O[nhds 0]
        (fun x : Point d ↦ ‖x‖ ^ (2 * theta - 1)) :=
    IsBigO.of_bound (4 * theta *
        lpAmbientConstant r d ^ (2 * theta - 1))
      (Filter.Eventually.of_forall fun x : Point d ↦ by
        have hlp := lpNorm_le_ambientConstant (d := d)
          (by linarith : 1 ≤ r) x
        have hrpow := Real.rpow_le_rpow (O3.lpNorm_nonneg r x) hlp
          (by linarith : 0 ≤ 2 * theta - 1)
        have hgrad := norm_kernelGradientVector_le hr htheta x
        rw [Real.norm_rpow_of_nonneg (norm_nonneg x)]
        calc
          ‖kernelGradientVector r theta x‖ ≤
              4 * theta * O3.lpNorm r x ^ (2 * theta - 1) := hgrad
          _ ≤ 4 * theta *
              (lpAmbientConstant r d * ‖x‖) ^
                  (2 * theta - 1) := by gcongr
          _ = (4 * theta *
              lpAmbientConstant r d ^ (2 * theta - 1)) *
                ‖x‖ ^ (2 * theta - 1) := by
                  rw [Real.mul_rpow (lpAmbientConstant_nonneg r d)
                    (norm_nonneg x)]
                  ring
          _ = (4 * theta *
              lpAmbientConstant r d ^ (2 * theta - 1)) *
                ‖‖x‖‖ ^ (2 * theta - 1) := by rw [norm_norm])
  have hlittle :
      (kernelGradientVector (d := d) r theta) =o[nhds 0]
        (fun x : Point d ↦ x) :=
    hbig.trans_isLittleO (norm_rpow_isLittleO_id (E := Point d) ha)
  exact HasFDerivAt.of_isLittleO (by
    simpa [hzeroG] using hlittle)
end V7.Stage5AboveTwoLower.S5AFinalRepair
