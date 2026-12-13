-- Prove2me | solution 2 for QuantumDivergenceSynchronization.hurwitz_dyson_beta_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:08.55363+00:00
-- url     : https://prove2.me/submissions/7f734eb9-98d9-4c1a-944c-86fd21498c20

import Mathlib
theorem solution (S Q : Int) (hS : 0 < S) (hQ : 0 ≤ Q) :
    0 < 4 * 2 * S + 4 * (2 - 2) * Q ∧
    0 < 4 * 4 * S + 4 * (4 - 2) * Q ∧
    4 * (1 - 2) = -4 := by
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
