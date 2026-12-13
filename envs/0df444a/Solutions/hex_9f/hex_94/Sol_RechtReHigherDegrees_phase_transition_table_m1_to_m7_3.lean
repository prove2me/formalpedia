-- Prove2me | solution 3 for RechtReHigherDegrees.phase_transition_table_m1_to_m7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:10.64883+00:00
-- url     : https://prove2.me/submissions/c3f18a09-7a0b-4843-b956-5e323bb94e45

import Mathlib
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2
theorem solution :
    -- Check finite gap sizes: (15 - 8) = 7 for m=6, (21 - 11) = 10 for m=7
    (15 : Int) - 8 = 7 ∧ (21 : Int) - 11 = 10 ∧
    -- Check 6 <= 7 < 8 (m=6 refuted at 6,7; proved >= 8) and 7 <= 10 < 11 (m=7 refuted at 7..10; proved >= 11)
    (6 : Int) < 8 ∧ (7 : Int) < 8 ∧ (10 : Int) < 11 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
