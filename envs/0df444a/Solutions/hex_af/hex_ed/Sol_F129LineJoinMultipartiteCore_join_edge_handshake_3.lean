-- Prove2me | solution 3 for F129LineJoinMultipartiteCore.join_edge_handshake
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:55.848551+00:00
-- url     : https://prove2.me/submissions/3eeda876-fee4-4209-8bf4-e81e4c1dcf5d

import Mathlib
theorem solution (n1 n2 m1 m2 : Nat) :
    (2 * m1 + n1 * n2) + (2 * m2 + n1 * n2) = 2 * (m1 + m2 + n1 * n2) := by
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
