-- Prove2me | solution 2 for ZeemanBochnerTwoLoopCerts.thm1_twisted_circulant_split_reduction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:54.059271+00:00
-- url     : https://prove2.me/submissions/9d4e3061-b186-4733-9ed8-48dad702da86

import Mathlib
theorem solution :
    Nat.blt 2 (2 * 2) = true ∧
    Nat.blt (2 * 2) (3 * 3) = true ∧
    Nat.blt (141421356 * 141421356) (2 * 100000000 * 100000000) = true ∧
    Nat.blt (2 * 100000000 * 100000000) (141421357 * 141421357) = true ∧
    Nat.blt (173205080 * 173205080) (3 * 100000000 * 100000000) = true ∧
    Nat.blt (3 * 100000000 * 100000000) (173205081 * 173205081) = true := by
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
