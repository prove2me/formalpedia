-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.repair_hessian_coefficient_lt_101_div_25_mul_r0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:41:46.655799+00:00
-- url     : https://prove2.me/submissions/5e46c5e4-1e80-4ad7-930e-a130af7f5a34

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Theorems.hex_a7.hex_a4.Thm_V7_Stage5AboveTwoLower_S5ARepair_repairTheta_lt_101_div_100
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    4 * repairTheta p d * (Stage5AboveTwoLower.kernelR0 p d - 1) <
      (101 / 25) * Stage5AboveTwoLower.kernelR0 p d := by
  have hr := Stage5AboveTwoLower.two_lt_kernelR0 hp hd
  have ht := repairTheta_lt_101_div_100 hp hd
  have hmul := mul_lt_mul_of_pos_right ht (sub_pos.mpr (by linarith :
    1 < Stage5AboveTwoLower.kernelR0 p d))
  nlinarith
end V7.Stage5AboveTwoLower.S5ARepair
