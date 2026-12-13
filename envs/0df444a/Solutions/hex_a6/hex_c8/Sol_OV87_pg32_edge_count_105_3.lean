-- Prove2me | solution 3 for OV87.pg32_edge_count_105
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:30.67995+00:00
-- url     : https://prove2.me/submissions/c019a79c-46bc-4113-8f7b-8157838ad747

import Mathlib
import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    ((List.range 15).map (fun i => popcount15 (incMask i))).foldl (· + ·) 0 = 105 := by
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
