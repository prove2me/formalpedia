-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.lowerKernelPhi_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:03:11.177447+00:00
-- url     : https://prove2.me/submissions/5e977b31-363e-426a-81c1-c181878a3203

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {r0 theta : ℝ} (hr0 : 0 < r0) (htheta : 0 < theta) :
    lowerKernelPhi (d := d) r0 theta 0 = 0 := by
  rw [lowerKernelPhi_eq_norm_power (by linarith)]
  rw [show lpNorm r0 (0 : Point d) = 0 by
    simpa only [lpNorm] using O3.lpNorm_zero (d := d) hr0]
  rw [Real.zero_rpow (by positivity : 2 * theta ≠ 0)]
  ring
end V7.Stage5AboveTwoLower
