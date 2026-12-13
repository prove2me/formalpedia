-- Prove2me | solution 3 for FrechetJordanPetzMlsi.thm22_petz_five_deficits_exact_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.194422+00:00
-- url     : https://prove2.me/submissions/ab03569d-67f1-44b1-b26a-4ce668c954f7

import Mathlib
theorem solution :
    ((0 : Int) < 6) /\ ((6 : Int) < 8) /\ ((8 : Int) < 9) /\ ((9 : Int) < 12) /\
    (24 - 12 = (12 : Int)) /\ (24 - 9 = (15 : Int)) /\ (24 - 8 = (16 : Int)) /\ (24 - 6 = (18 : Int)) := by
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
