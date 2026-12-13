-- Prove2me | solution 2 for Airr_8WZR05.ym146_d4_star_hypergraph_and_stein_ladder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.14903+00:00
-- url     : https://prove2.me/submissions/8d3ff410-1a82-48bd-a8d2-965dc01970f9

import Mathlib
theorem solution :
    Nat.beq (8 + 24 + 32 + 8) 72 = true ∧
    Nat.beq (8 * 7 + 112 * 1) 168 = true ∧
    Nat.beq (14 * 1 + 6 * 7 + 36 * 2 + 8 * 7 + 112 * 1) (2 * 148) = true ∧
    Nat.beq (8 * 21 + 8 * 38 + 2 * 24) (4 * 130) = true ∧
    Nat.beq (12 * 24 + 12 * 60 + 16 * 21) (16 * 84) = true ∧
    Nat.beq (2 * 84) 168 = true := by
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
