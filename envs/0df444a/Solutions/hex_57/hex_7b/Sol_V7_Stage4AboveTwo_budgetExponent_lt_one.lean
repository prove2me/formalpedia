-- Prove2me | solution 1 for V7.Stage4AboveTwo.budgetExponent_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:18.017705+00:00
-- url     : https://prove2.me/submissions/9fdbedb4-0063-4bc4-b30f-0d4f32136573

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    aboveBudgetExponent p < 1 := by
  unfold aboveBudgetExponent
  rw [div_lt_one (by linarith : 0 < p)]
  linarith
end V7.Stage4AboveTwo
