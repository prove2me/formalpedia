-- Prove2me | solution 3 for FunctionalBatchCodes.T16_double_projective_simplex_s2_exact_capacity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:20.972402+00:00
-- url     : https://prove2.me/submissions/f7437c4e-3175-4064-9f38-de64fceafbf2

import Mathlib
import Definitions.hex_23.hex_44.Def_FunctionalBatchCodesCert_82GB9P

open FunctionalBatchCodes
theorem solution (q s1 : Nat)
    (hs1_lo : 2 ≤ s1) (hs1_hi : s1 ≤ q + 2) :
    s1 + 2 * (q + 2 - s1) ≤ 2 * (q + 1) := by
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
