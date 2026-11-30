-- Prove2me | solution 1 for V7.Stage4AboveTwo.budgetConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:26:15.543798+00:00
-- url     : https://prove2.me/submissions/41d40cf7-3924-4c36-bac0-52b6b139933a

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_3f.hex_e6.Thm_V7_Stage4AboveTwo_errorConstant_pos

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < aboveBudgetConstant p := by
  unfold aboveBudgetConstant
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (errorConstant_pos hp)
end V7.Stage4AboveTwo
