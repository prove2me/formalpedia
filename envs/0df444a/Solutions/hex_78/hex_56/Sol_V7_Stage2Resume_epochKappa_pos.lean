-- Prove2me | solution 1 for V7.Stage2Resume.epochKappa_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:42:44.963086+00:00
-- url     : https://prove2.me/submissions/b23bfb8a-b295-471b-ab98-5d2b47021a52

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
import Theorems.hex_2c.hex_1c.Thm_V7_Stage2Resume_epochScale_pos
import Theorems.hex_0e.hex_ba.Thm_V7_Stage2Resume_epochRadius_pos

set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
namespace V7.Stage2Resume
theorem _root_.solution {eps G Ma : ℝ} (heps : 0 < eps) (hG : 0 < G)
    (hMa : 0 < Ma) (s j : ℕ) :
    0 < (((2 : ℝ) ^ s * Ma) *
      ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) :=
  div_pos (mul_pos (epochScale_pos hMa s) (epochRadius_pos hG hMa s j)) heps
end V7.Stage2Resume
