-- Prove2me | solution 1 for V7.Stage4AboveTwo.hpConstant_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:18:18.749057+00:00
-- url     : https://prove2.me/submissions/9dee1821-9b97-4d4e-9b93-b64940a43e7f

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_da.hex_7b.Thm_V7_Stage4AboveTwo_growthConstant_pos

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < aboveHp p := by
  unfold aboveHp
  exact div_pos
    (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _))
    (mul_pos (mul_pos (by norm_num) (by linarith)) (growthConstant_pos hp))
end V7.Stage4AboveTwo
