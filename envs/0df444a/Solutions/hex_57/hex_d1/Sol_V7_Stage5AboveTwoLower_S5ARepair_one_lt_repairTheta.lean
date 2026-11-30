-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.one_lt_repairTheta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:40:33.323837+00:00
-- url     : https://prove2.me/submissions/07e35de9-e51d-4406-922c-cc57f6e71a8b

import Definitions.hex_b5.hex_c9.Def_V7_Proofs_Stage5AboveTwoLower_Parameters
import Definitions.hex_ff.hex_30.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_Parameters
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (hd : 2 ≤ d) :
    1 < repairTheta p d := by
  unfold repairTheta
  have hr := Stage5AboveTwoLower.two_lt_kernelR0 hp hd
  have hfrac : 0 < (Stage5AboveTwoLower.kernelR0 p d - 2) /
      (100 * Stage5AboveTwoLower.kernelR0 p d) := by positivity
  linarith
end V7.Stage5AboveTwoLower.S5ARepair
