-- Prove2me | solution 2 for D4G1BianchiPolymerCerts.clustering_and_vertex_degree
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.546675+00:00
-- url     : https://prove2.me/submissions/ebed8d36-e84e-4532-bcb7-d80242967046

import Mathlib
theorem solution :
    (3 * 21 + 3 * 3 = 72) ∧
    (4 * 10 + 4 * 4 = 56) ∧
    (72 * 35 = 12 * 210) ∧
    (56 * 95 = 28 * 190) ∧
    (Nat.blt (28 * 35) (12 * 95) = true) ∧
    (264 * 3 = 11 * 72) := by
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
