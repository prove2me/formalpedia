-- Prove2me | solution 2 for LineSubdivisionCore.q_line_kn_odd_mult
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:57.651804+00:00
-- url     : https://prove2.me/submissions/c618fc15-4aac-48f0-9a6d-a33898323f16

import Mathlib
theorem solution (n m : Nat) (hn : 5 ≤ n) (hm : 2 * n ≤ m) :
    (n - 1) + 1 + (m - 2 * n + 1) + (n - 2) + 1 = m := by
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
