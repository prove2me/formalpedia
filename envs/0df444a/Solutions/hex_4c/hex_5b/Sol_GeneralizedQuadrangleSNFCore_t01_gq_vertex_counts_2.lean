-- Prove2me | solution 2 for GeneralizedQuadrangleSNFCore.t01_gq_vertex_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:52.559267+00:00
-- url     : https://prove2.me/submissions/eb454569-a111-4f52-a636-d062c5cbdaec

import Mathlib
import Definitions.hex_d1.hex_9b.Def_GeneralizedQuadrangleSNFCore_98YA0X

open GeneralizedQuadrangleSNFCore
theorem solution :
    gqOrder 2 2 = 15 ∧ gqDeg 2 2 = 6 ∧
    gqOrder 2 4 = 27 ∧ gqDeg 2 4 = 10 ∧
    gqOrder 3 3 = 40 ∧ gqDeg 3 3 = 12 ∧
    gqOrder 4 2 = 45 ∧ gqDeg 4 2 = 12 := by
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
