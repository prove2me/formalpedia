-- Prove2me | solution 3 for YM247.d4_projected_triangle_unit_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.062486+00:00
-- url     : https://prove2.me/submissions/92574f33-0bdd-49e1-9263-b340f2a98ba5

import Mathlib
import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247
theorem solution :
    myAll (fun p =>
      let min0 := intMin 0 (intMin p.1.1 p.2.1)
      let max0 := intMax 0 (intMax p.1.1 p.2.1)
      let min1 := intMin 0 (intMin p.1.2.1 p.2.2.1)
      let max1 := intMax 0 (intMax p.1.2.1 p.2.2.1)
      intLe (max0 - min0) 1 && intLe (max1 - min1) 1) d4OriginTriangles = true := by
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
