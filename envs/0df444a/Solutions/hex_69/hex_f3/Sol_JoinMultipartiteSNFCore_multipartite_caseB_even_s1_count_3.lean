-- Prove2me | solution 3 for JoinMultipartiteSNFCore.multipartite_caseB_even_s1_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:57.689994+00:00
-- url     : https://prove2.me/submissions/b2c4627a-ba59-4c2c-b923-ffa8eee3d80c

import Mathlib
theorem solution (N k r1 : Nat)
    (hk : k = r1 + 1) (hN : N ≥ r1 + 2) :
    (k - 1) + (N - 2 - r1 + 1) + 1 = N := by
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
