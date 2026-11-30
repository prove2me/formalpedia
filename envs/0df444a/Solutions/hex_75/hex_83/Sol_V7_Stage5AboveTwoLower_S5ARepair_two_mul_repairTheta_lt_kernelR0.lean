-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.two_mul_repairTheta_lt_kernelR0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:33.987818+00:00
-- url     : https://prove2.me/submissions/5374f473-ce28-428c-8cd8-51e898d93805

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    2 * repairTheta p d < Stage5AboveTwoLower.kernelR0 p d := by
  unfold repairTheta
  have hr := Stage5AboveTwoLower.two_lt_kernelR0 hp hd
  have hden : 0 < 50 * Stage5AboveTwoLower.kernelR0 p d := by positivity
  have hsmall : (Stage5AboveTwoLower.kernelR0 p d - 2) /
      (50 * Stage5AboveTwoLower.kernelR0 p d) <
        Stage5AboveTwoLower.kernelR0 p d - 2 := by
    rw [div_lt_iff₀ hden]
    nlinarith [mul_pos (sub_pos.mpr hr)
      (by nlinarith : 0 < 50 * Stage5AboveTwoLower.kernelR0 p d - 1)]
  have hid :
      2 * (1 + (Stage5AboveTwoLower.kernelR0 p d - 2) /
        (100 * Stage5AboveTwoLower.kernelR0 p d)) =
      2 + (Stage5AboveTwoLower.kernelR0 p d - 2) /
        (50 * Stage5AboveTwoLower.kernelR0 p d) := by
    field_simp [ne_of_gt hr]
    ring
  rw [hid]
  linarith
end V7.Stage5AboveTwoLower.S5ARepair
