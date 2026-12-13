-- Prove2me | solution 2 for BiasedGraphLorentzianWall.canonical_wall_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.834249+00:00
-- url     : https://prove2.me/submissions/86e90531-90c8-4292-aca1-dd94f952e8ac

import Mathlib
theorem solution (a d : Int) :
    (a * (2 - 1) - 2 * 2 * d = a - 4 * d) ∧
    (a * (3 - 1) - 2 * 3 * d = 2 * (a - 3 * d)) ∧
    (a * (4 - 1) - 2 * 4 * d = 3 * a - 8 * d) ∧
    (a * (5 - 1) - 2 * 5 * d = 2 * (2 * a - 5 * d)) := by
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
