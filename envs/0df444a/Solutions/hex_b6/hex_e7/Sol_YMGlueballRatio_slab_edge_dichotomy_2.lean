-- Prove2me | solution 2 for YMGlueballRatio.slab_edge_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:53.070863+00:00
-- url     : https://prove2.me/submissions/ab8c193c-29cc-4507-805d-ea7efa14166d

import Mathlib
import Definitions.hex_59.hex_c4.Def_GlueballRatioCerts_8YMAN6

open YMGlueballRatio
theorem solution (v e : Nat) (hv : v >= 4) (hdeg : 2 * e >= 2 * v)
    (h4 : v = 4 -> e <= 4) (h5 : v = 5 -> e >= 6) : e = 4 \/ e >= 6 := by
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
