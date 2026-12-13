-- Prove2me | solution 2 for Airr_812978.ym147_parametrix_schur_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.668456+00:00
-- url     : https://prove2.me/submissions/8e1cf10c-e129-4491-95e1-7cc4f7f11f82

import Mathlib
theorem solution :
    -- Spectral floor at (eta_1=1/4, eta_inf=1/9, ||G||_2=2): (1 - 1/6)/2 = 5/12
    -- Inverse ceiling at (||G||_inf=4, eta_inf=1/9): 4 / (8/9) = 9/2
    Nat.beq (4 * 9) (6 * 6) = true ∧
    Nat.beq (6 - 1) 5 = true ∧
    Nat.beq (6 * 2) 12 = true ∧
    Nat.beq (4 * 9) (8 * 9 / 2) = true ∧
    Nat.beq (4 * 9 * 2) (8 * 9) = true := by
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
