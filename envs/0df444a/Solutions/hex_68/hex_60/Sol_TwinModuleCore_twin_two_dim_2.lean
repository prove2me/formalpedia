-- Prove2me | solution 2 for TwinModuleCore.twin_two_dim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:56.601622+00:00
-- url     : https://prove2.me/submissions/03c30cb1-bbb5-4cd2-ade0-2fe495db734a

import Mathlib
theorem solution (m1 m2 r : Nat) (h1 : 2 ≤ m1) (h2 : 2 ≤ m2) :
    (m1 - 2) + (m2 - 2) + 4 + r = m1 + m2 + r := by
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
