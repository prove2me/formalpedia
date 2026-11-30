-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AHessianContinuity.hessianCoordConstant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:28:14.295463+00:00
-- url     : https://prove2.me/submissions/5e5934f3-9b81-41f3-b572-5b9537d1c050

import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_1d.hex_a7.Def_V7_Proofs_Stage5AboveTwoLowerS5AHessianContinuity_HessianContinuity
import Theorems.hex_ed.hex_2e.Thm_V7_Stage5AboveTwoLower_S5AFinalRepair_lpAmbientConstant_nonneg


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AHessianContinuity
open S5ARepair S5AFinalRepair
namespace V7.Stage5AboveTwoLower.S5AHessianContinuity
theorem _root_.solution {r theta : ℝ}
    (hr : 2 < r) (htheta : 1 < theta) {d : ℕ} :
    0 ≤ hessianCoordConstant r theta d := by
  unfold hessianCoordConstant
  refine mul_nonneg (mul_nonneg (by norm_num) (by linarith)) ?_
  exact add_nonneg
    (mul_nonneg (mul_nonneg (abs_nonneg _) (by linarith))
      (lpAmbientConstant_nonneg r d))
    (by linarith)
end V7.Stage5AboveTwoLower.S5AHessianContinuity
