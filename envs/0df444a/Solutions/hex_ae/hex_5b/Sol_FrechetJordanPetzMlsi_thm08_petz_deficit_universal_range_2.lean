-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm08_petz_deficit_universal_range
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:16.01432+00:00
-- url     : https://prove2.me/submissions/ebf21606-f50f-48cd-b7c3-bdf10c8e9b21

import Mathlib
theorem solution (n d : Int) (hlo : -d <= n) (hhi : n <= 0) :
    0 <= d + n /\ d + n <= d /\ ((d + n = 0) <-> n = -d) /\ ((d + n = d) <-> n = 0) := by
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
