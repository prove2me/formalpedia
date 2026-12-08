-- Prove2me | solution 3 for V7.Stage2Resume.epochKappa_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:12:18.450986+00:00
-- url     : https://prove2.me/submissions/e93ceb77-6302-4524-8e96-fe38962555b4

import Definitions.hex_4c.hex_0d.Def_V7_Proofs_Stage2_Controller
import Definitions.hex_c1.hex_02.Def_V7_Proofs_Stage2Resume_Positivity
set_option autoImplicit true
open V7
open V7.Stage2Resume
open scoped BigOperators
theorem solution {eps G Ma : ℝ} (heps : 0 < eps) (hG : 0 < G)
    (hMa : 0 < Ma) (s j : ℕ) :
    0 < (((2 : ℝ) ^ s * Ma) *
      ((2 : ℝ) ^ j * G / ((2 : ℝ) ^ s * Ma)) / eps) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold eps; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
