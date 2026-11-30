-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.lowerKernelPhi_eq_norm_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:02:01.504749+00:00
-- url     : https://prove2.me/submissions/aef664fc-dc2a-4237-9e64-66f932a35cfa

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Theorems.hex_58.hex_a6.Thm_O3_Experimental_lpNorm_rpow_eq_lpPower
import Theorems.hex_cc.hex_16.Thm_O3_lpNorm_nonneg


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {r0 theta : ℝ} (hr0 : r0 ≠ 0)
    (x : Point d) :
    lowerKernelPhi r0 theta x =
      2 * (lpNorm r0 x) ^ (2 * theta) := by
  change 2 * (O3.lpPower r0 x) ^ (2 * theta / r0) = _
  rw [← O3.Experimental.lpNorm_rpow_eq_lpPower hr0]
  rw [← Real.rpow_mul (O3.lpNorm_nonneg r0 x)]
  congr 2
  field_simp
end V7.Stage5AboveTwoLower
