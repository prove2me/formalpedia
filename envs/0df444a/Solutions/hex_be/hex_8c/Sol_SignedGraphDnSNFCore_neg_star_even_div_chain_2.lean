-- Prove2me | solution 2 for SignedGraphDnSNFCore.neg_star_even_div_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:38.267667+00:00
-- url     : https://prove2.me/submissions/5f62eb1a-e829-4092-ad97-c2470de07b8f

import Mathlib
theorem solution (q r : Nat) :
    (2 ∣ 2 * q) ∧ (2 * q ∣ r * (2 * q - 1 - r) * (2 * q)) := by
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
