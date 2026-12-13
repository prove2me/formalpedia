-- Prove2me | solution 2 for FoldedCubeStarConesSNF.fc_bd_cart_eps1_a2_square_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:50.756271+00:00
-- url     : https://prove2.me/submissions/e832c603-5bb5-4b3f-9c8e-6a55f37b0a2b

import Mathlib
theorem solution (d m : Nat) :
    ((2 - 1) * ((d + 3) * (d + 3)) = (2 - 1) * m) ↔ m = (d + 3) * (d + 3) := by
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
