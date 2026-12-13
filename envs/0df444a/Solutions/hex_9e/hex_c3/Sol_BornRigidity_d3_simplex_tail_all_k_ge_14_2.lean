-- Prove2me | solution 2 for BornRigidity.d3_simplex_tail_all_k_ge_14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:39:39.356718+00:00
-- url     : https://prove2.me/submissions/251d69f1-495f-470d-8657-047cf9c0c15c

import Mathlib
import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity
theorem solution (k : Nat) (hk : k >= 14) :
    97 * 32 * (k + 1) > 180 * 243 := by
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
