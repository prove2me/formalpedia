-- Prove2me | solution 2 for PermutohedronHallSharp.window_compression_and_cascade_order
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:10.45257+00:00
-- url     : https://prove2.me/submissions/5ecdf74f-f6dd-413f-ba2d-287134c1cc52

import Mathlib
import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp
theorem solution :
    (13 * 39 - 28 * 18 = 3 ∧ 18 * 39 = 3 * 234) ∧
    (277 * 104 - 75 * 384 = 8 ∧ 384 * 104 = 8 * 4992) ∧
    (4992 * 3 = 64 * 234) ∧
    (85993 * 104 - 75 * 119211 = 2447 ∧ 2447 * 21 < 12397944 / 234) ∧
    (721351194 * 9205241777 < 6640212152 * 1000000000) ∧
    (6640212152 * 715248 < 515945 * 9205241777) ∧
    (515945 * 71373 < 51485 * 715248) ∧
    (51485 * 119211 < 85993 * 71373) ∧
    (85993 * 384 < 277 * 119211) ∧
    (277 * 18 < 13 * 384) := by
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
