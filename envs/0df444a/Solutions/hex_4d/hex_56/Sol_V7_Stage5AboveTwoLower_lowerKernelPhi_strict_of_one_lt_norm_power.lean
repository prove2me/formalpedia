-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.lowerKernelPhi_strict_of_one_lt_norm_power
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:15.385056+00:00
-- url     : https://prove2.me/submissions/ccc0749b-5840-449b-bf17-61d324df626e

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_17.hex_fe.Def_V7_Proofs_Stage5AboveTwoLower_KernelElementary
import Theorems.hex_ae.hex_18.Thm_V7_Stage5AboveTwoLower_lowerKernelPhi_eq_norm_power

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLower
theorem _root_.solution {r0 theta : ℝ}
    (hr0 : 0 < r0) (x : Point d)
    (hx : 1 < (lpNorm r0 x) ^ (2 * theta)) :
    1 < lowerKernelPhi r0 theta x := by
  rw [lowerKernelPhi_eq_norm_power (by linarith)]
  nlinarith
end V7.Stage5AboveTwoLower
