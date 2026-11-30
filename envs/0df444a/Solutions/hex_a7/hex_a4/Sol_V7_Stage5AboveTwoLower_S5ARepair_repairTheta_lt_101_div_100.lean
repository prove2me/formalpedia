-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.repairTheta_lt_101_div_100
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:34.562812+00:00
-- url     : https://prove2.me/submissions/bff30902-9e84-414e-96ba-adecb2dc1700

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    repairTheta p d < 101 / 100 := by
  unfold repairTheta
  have hr := Stage5AboveTwoLower.two_lt_kernelR0 hp hd
  have hden : 0 < 100 * Stage5AboveTwoLower.kernelR0 p d := by positivity
  have hfrac : (Stage5AboveTwoLower.kernelR0 p d - 2) /
      (100 * Stage5AboveTwoLower.kernelR0 p d) < 1 / 100 := by
    rw [div_lt_iff₀ hden]
    nlinarith
  linarith
end V7.Stage5AboveTwoLower.S5ARepair
