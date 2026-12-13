-- Prove2me | solution 3 for SkewTournamentSNFCore.paley_join_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:51.797993+00:00
-- url     : https://prove2.me/submissions/39e60ac3-6a94-471b-99a0-15c719da801a

import Mathlib
theorem solution (a b : Nat) :
    (2 * a + 2 * b + 4) + (2 * a) + (2 * b) + 2 = (4 * a + 3) + (4 * b + 3) := by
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
