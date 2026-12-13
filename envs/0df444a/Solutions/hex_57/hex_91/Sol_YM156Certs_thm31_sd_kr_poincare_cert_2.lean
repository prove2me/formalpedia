-- Prove2me | solution 2 for YM156Certs.thm31_sd_kr_poincare_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.720455+00:00
-- url     : https://prove2.me/submissions/3235f6da-ffe6-45c9-955c-26717801a515

import Mathlib
theorem solution :
    Nat.beq (2 * 2 * 2 * 4) (1 * 3 * 3 * 3 + 5) = true ∧
    Nat.beq (3 * 3 * 3 * 5) (2 * 4 * 4 * 4 + 7) = true ∧
    Nat.beq (4 * 4 * 4 * 6) (3 * 5 * 5 * 5 + 9) = true ∧
    Nat.beq (5 * 5 * 5 * 7) (4 * 6 * 6 * 6 + 11) = true ∧
    Nat.beq (3 * 5 + 1) (4 * 4) = true := by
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
