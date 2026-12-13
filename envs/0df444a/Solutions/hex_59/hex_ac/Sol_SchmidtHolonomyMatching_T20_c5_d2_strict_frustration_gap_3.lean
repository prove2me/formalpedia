-- Prove2me | solution 3 for SchmidtHolonomyMatching.T20_c5_d2_strict_frustration_gap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:10:30.190145+00:00
-- url     : https://prove2.me/submissions/c05e643d-df37-4457-bf06-f0ed8c3ca2d3

import Mathlib
theorem solution :
    (5 : Int) < 8 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | linarith
  | nlinarith
  | positivity
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | positivity | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
