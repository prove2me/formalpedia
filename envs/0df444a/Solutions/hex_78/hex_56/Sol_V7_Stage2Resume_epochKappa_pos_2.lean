-- Prove2me | solution 2 for V7.Stage2Resume.epochKappa_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:17:38.244484+00:00
-- url     : https://prove2.me/submissions/8343a536-754d-4120-8eca-d2b72374511a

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
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
