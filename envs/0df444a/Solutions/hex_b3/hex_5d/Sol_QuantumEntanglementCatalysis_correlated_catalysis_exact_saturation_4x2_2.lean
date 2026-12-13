-- Prove2me | solution 2 for QuantumEntanglementCatalysis.correlated_catalysis_exact_saturation_4x2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.800793+00:00
-- url     : https://prove2.me/submissions/86bf9b10-0f69-4637-9ccd-a4fa8d162001

import Mathlib
theorem solution :
    -- Scale by 120: p x u_2 = (30, 30, 10, 10, 10, 10, 10, 10)
    -- P_SC sorted = (30, 30, 24, 24, 6, 6, 0, 0)
    -- q x u_2 = [[27, 27], [27, 27], [6, 6], [0, 0]]
    -- Marginals: row sums (54, 54, 12, 0), col sums (60, 60)
    (30 + 24 = 54) ∧ (24 + 30 = 54) ∧ (6 + 6 = 12) ∧
    (30 + 24 + 6 + 0 = 60) ∧ (24 + 30 + 6 + 0 = 60) ∧
    -- Majorization p x u_2 <= P_SC:
    (30 ≤ 30) ∧ (60 ≤ 60) ∧ (70 ≤ 84) ∧ (80 ≤ 108) ∧ (90 ≤ 114) ∧ (100 ≤ 120) ∧ (110 ≤ 120) ∧
    -- Exact L^1 norm: |30-27| + |24-27| + |24-27| + |30-27| = 12 = 2 * (60 - 54) = 4 * (60 - 54) / 2
    (3 + 3 + 3 + 3 = 12) ∧ (12 = 2 * (60 - 54)) := by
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
