-- Prove2me | solution 3 for YmActionUniversality.odd_cubes_and_symanzik_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:49.646318+00:00
-- url     : https://prove2.me/submissions/fbd30ef8-ba29-4342-8d83-dd1ae4dd6e07

import Mathlib
import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality
theorem solution :
    (List.range 12).all (fun N =>
      decide (sumOddCubes N + N * N = 2 * N * N * N * N)) = true ∧
    270 * 2 = 36 * 15 := by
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
