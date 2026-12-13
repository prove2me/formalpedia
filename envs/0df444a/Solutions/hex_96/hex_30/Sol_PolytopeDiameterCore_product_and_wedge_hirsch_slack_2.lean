-- Prove2me | solution 2 for PolytopeDiameterCore.product_and_wedge_hirsch_slack
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:44.01596+00:00
-- url     : https://prove2.me/submissions/bb99d9d3-a71e-4c86-9cbf-0e343fedfcae

import Mathlib
import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore
theorem solution (d1 n1 d2 n2 k : Int) :
    ((n1 + n2) - (d1 + d2) = (n1 - d1) + (n2 - d2)) ∧
    ((n1 + k) - (d1 + k) = n1 - d1) := by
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
