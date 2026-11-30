-- Prove2me | solution 1 for V7.Stage4AboveTwo.conjugate_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:30:22.301617+00:00
-- url     : https://prove2.me/submissions/80725844-ed05-4339-bd05-ba07053bbd01

import Definitions.hex_a2.hex_90.Def_V7_Proofs_Stage4AboveTwo_Geometry
import Definitions.hex_bc.hex_ed.Def_V7_Proofs_Stage4AboveTwo_Constants
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent


set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution {p : ℝ} (hp : 2 < p) :
    0 < conjugateExponent p := lt_trans (by norm_num) <|
      O3.one_lt_conjugateExponent (by linarith)
end V7.Stage4AboveTwo
