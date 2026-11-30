-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.continuousAt_kernelHessian_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:50:27.892002+00:00
-- url     : https://prove2.me/submissions/dff8138e-3704-46e0-addb-4880eacb2706

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_7e.hex_b0.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_kernelHessian_zero
import Theorems.hex_04.hex_8f.Thm_V7_Stage5AboveTwoLower_S5AHessianContinuity_norm_kernelHessian_le_ambient_rpow
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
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
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) (htr : 2 * theta < r) {d : ℕ} :
    ContinuousAt (kernelHessian (d := d) r theta) 0 := by
  rw [ContinuousAt, kernelHessian_zero hr htheta htr]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero
    (fun x : Point d ↦ norm_nonneg (kernelHessian r theta x))
    (fun x : Point d ↦ norm_kernelHessian_le_ambient_rpow hr htheta htr x)
  have hpow : ContinuousAt
      (fun x : Point d ↦ ‖x‖ ^ (2 * theta - 2)) 0 :=
    continuousAt_id.norm.rpow_const (Or.inr (by linarith : 0 ≤ 2 * theta - 2))
  have hc : ContinuousAt
      (fun _ : Point d ↦ hessianAmbientConstant r theta d) 0 := continuousAt_const
  have hbound : ContinuousAt
      (fun x : Point d ↦ hessianAmbientConstant r theta d *
        ‖x‖ ^ (2 * theta - 2)) 0 := by
    change ContinuousAt
      ((fun _ : Point d ↦ hessianAmbientConstant r theta d) *
        (fun x : Point d ↦ ‖x‖ ^ (2 * theta - 2))) 0
    exact hc.mul hpow
  simpa [Real.zero_rpow (by linarith : 2 * theta - 2 ≠ 0)] using hbound.tendsto
end V7.Stage5AboveTwoLower.S5AHessianContinuity
