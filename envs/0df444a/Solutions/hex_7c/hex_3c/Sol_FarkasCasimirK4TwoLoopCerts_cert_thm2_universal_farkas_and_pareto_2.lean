-- Prove2me | solution 2 for FarkasCasimirK4TwoLoopCerts.cert_thm2_universal_farkas_and_pareto
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.262238+00:00
-- url     : https://prove2.me/submissions/5463e329-b5f9-4fa2-8f85-eb67375229ea

import Mathlib
theorem solution :
    (Nat.blt 4 5 = true) ∧
    (Nat.blt (2236 * 2236) 5000000 = true) ∧
    (Nat.blt 4 11 = true) ∧
    (28 - 3 = 25) ∧
    (81 - 56 = 25) ∧
    (Nat.blt 25 (60 - 28) = true) := by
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
