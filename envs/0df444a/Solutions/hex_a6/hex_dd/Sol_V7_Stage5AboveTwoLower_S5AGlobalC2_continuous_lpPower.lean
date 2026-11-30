-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5AGlobalC2.continuous_lpPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:15.917603+00:00
-- url     : https://prove2.me/submissions/1b76ae46-2b63-4ada-bfcf-67a31be58171

import Definitions.hex_8a.hex_6c.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Core
import Definitions.hex_25.hex_a6.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Continuity
import Theorems.hex_65.hex_5c.Thm_V7_Stage5AboveTwoLower_S5ARepair_hasFDerivAt_lpPower


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5AGlobalC2
open S5ARepair S5AFinalRepair S5AHessianContinuity
namespace V7.Stage5AboveTwoLower.S5AGlobalC2
theorem _root_.solution {r : ℝ} (hr : 2 < r) {d : ℕ} :
    Continuous (O3.lpPower (d := d) r) := by
  have hd : Differentiable ℝ (O3.lpPower (d := d) r) :=
    fun x ↦ (hasFDerivAt_lpPower (by linarith : 1 < r) x).differentiableAt
  exact hd.continuous
end V7.Stage5AboveTwoLower.S5AGlobalC2
