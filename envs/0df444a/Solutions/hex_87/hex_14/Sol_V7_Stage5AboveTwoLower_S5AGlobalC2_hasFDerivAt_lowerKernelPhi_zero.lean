-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.hasFDerivAt_lowerKernelPhi_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:44:52.079449+00:00
-- url     : https://prove2.me/submissions/0a48c36a-e46a-4853-9f4c-7aacfd86c3b8

import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Theorems.hex_85.hex_0b.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelFDeriv_zero
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg
import Theorems.hex_5f.hex_dd.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpNorm_le_ambientConstant
import Theorems.hex_d3.hex_1b.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_norm_rpow_isLittleO_id
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power
import Theorems.hex_1d.hex_91.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_nonneg
import Theorems.hex_4f.hex_19.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_zero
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
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    HasFDerivAt (lowerKernelPhi (d := d) r theta)
      (kernelFDeriv r theta 0) 0 := by
  rw [kernelFDeriv_zero hr htheta htr]
  have ha : 1 < 2 * theta := by linarith
  have hbig :
      (lowerKernelPhi (d := d) r theta) =O[nhds 0]
        (fun x : Point d ↦ ‖x‖ ^ (2 * theta)) :=
    IsBigO.of_bound (2 * lpAmbientConstant r d ^ (2 * theta))
      (Filter.Eventually.of_forall fun x : Point d ↦ by
        have hlp := lpNorm_le_ambientConstant (d := d)
          (by linarith : 1 ≤ r) x
        have hrpow := Real.rpow_le_rpow (O3.lpNorm_nonneg r x) hlp
          (by linarith : 0 ≤ 2 * theta)
        rw [Real.norm_eq_abs,
          abs_of_nonneg (Stage5AboveTwoLower.lowerKernelPhi_nonneg x),
          Stage5AboveTwoLower.lowerKernelPhi_eq_norm_power (by linarith : r ≠ 0)]
        calc
          2 * O3.lpNorm r x ^ (2 * theta) ≤
              2 * (lpAmbientConstant r d * ‖x‖) ^ (2 * theta) := by gcongr
          _ = (2 * lpAmbientConstant r d ^ (2 * theta)) *
              ‖x‖ ^ (2 * theta) := by
            rw [Real.mul_rpow (lpAmbientConstant_nonneg r d) (norm_nonneg x)]
            ring
          _ = (2 * lpAmbientConstant r d ^ (2 * theta)) *
              ‖‖x‖ ^ (2 * theta)‖ := by
            rw [Real.norm_rpow_of_nonneg (norm_nonneg x), norm_norm])
  have hlittle :
      (lowerKernelPhi (d := d) r theta) =o[nhds 0]
        (fun x : Point d ↦ x) :=
    hbig.trans_isLittleO (norm_rpow_isLittleO_id (E := Point d) ha)
  apply HasFDerivAt.of_isLittleO
  simpa [Stage5AboveTwoLower.lowerKernelPhi_zero (d := d)
    (by linarith : 0 < r) (by linarith : 0 < theta)] using hlittle
end V7.Stage5AboveTwoLower.S5AGlobalC2
