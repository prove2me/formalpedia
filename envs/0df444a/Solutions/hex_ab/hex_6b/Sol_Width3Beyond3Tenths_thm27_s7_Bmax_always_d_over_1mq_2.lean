-- Prove2me | solution 2 for Width3Beyond3Tenths.thm27_s7_Bmax_always_d_over_1mq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:43.86102+00:00
-- url     : https://prove2.me/submissions/b66bc8c9-7467-49dc-94b1-e8f2806cabe6

import Mathlib
import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG

open Width3Beyond3Tenths
theorem solution
    (S d q : Int) (hS : 0 < S) (_hq0 : 0 ≤ q) (hqd : q ≤ d) (hd : 10000 * d ≤ 3045 * S) :
    2 * S < 3 * (S - q) := by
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
