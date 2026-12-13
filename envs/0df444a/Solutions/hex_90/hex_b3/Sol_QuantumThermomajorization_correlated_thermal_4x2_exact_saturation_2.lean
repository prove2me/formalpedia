-- Prove2me | solution 2 for QuantumThermomajorization.correlated_thermal_4x2_exact_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.649804+00:00
-- url     : https://prove2.me/submissions/ed95ace0-4235-4647-9aff-ae6a82f3dcdd

import Mathlib
theorem solution :
    -- Row marginals (80*q = [28, 16, 8, 28]):
    (18 + 10 = 28) ∧ (15 + 1 = 16) ∧ (6 + 2 = 8) ∧ (21 + 7 = 28) ∧
    -- Col marginals (80*c = [60, 20]):
    (18 + 15 + 6 + 21 = 60) ∧ (10 + 1 + 2 + 7 = 20) ∧
    -- Exact L^1 distance: |18-21| + |10-7| + |15-12| + |1-4| = 12 = 4 * 3:
    (3 + 3 + 3 + 3 = 12) ∧ (12 = 4 * 3) ∧
    -- Lorenz curve of p x c (scaled: x in 10ths, y in 80ths):
    --   (0,0) -> (3, 54) -> (6, 72) -> (8, 78) -> (10, 80)
    -- Lorenz curve of P_SC (sorted slopes: 18/1=18, 15/1=15, 21/2=10.5, 10/1=10, 6/1=6, 7/2=3.5, 2/1=2, 1/1=1):
    --   x in 10ths: [0, 1, 2, 4, 5, 6, 8, 9, 10]
    --   y in 80ths: [0, 18, 33, 54, 64, 70, 77, 79, 80]
    -- Check L(p x c)(x) >= L(P_SC)(x) at all 7 interior breakpoints of P_SC:
    (18 ≤ 18) ∧ (33 ≤ 36) ∧ (54 ≤ 60) ∧ (64 ≤ 66) ∧ (70 ≤ 72) ∧ (77 ≤ 78) ∧ (79 ≤ 79) := by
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
