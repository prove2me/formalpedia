-- Prove2me | solution 2 for YM136Certs.riccati_thompson_basel_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:39.43185+00:00
-- url     : https://prove2.me/submissions/89ae0309-b366-481d-b6ee-7089d13103a7

import Mathlib
theorem solution :
    (5 * 5 == 3 * 3 + 16) = true ∧
    Nat.blt (1 * 25) (16 * 4) = true ∧
    Nat.blt (4 * 9) (25 * 3) = true ∧
    Nat.blt (2 * 12) 25 = true ∧
    (4 * 11 * 15 == 3 * 10 * 22) = true := by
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
