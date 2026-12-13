-- Prove2me | solution 2 for OV99.quantum_design_census_and_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:58.397582+00:00
-- url     : https://prove2.me/submissions/2ccf194e-3427-4c8b-a617-83e6f1e84de3

import Mathlib
import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3
theorem solution :
    (1 * 2 = 1 * 2 ∧ 1 * 2 < 3 * 2) ∧
    (1 * 1 = 1 * 1 ∧ 1 * 5 < 12 * 1) ∧
    (1 * 3 < 4 * 1 ∧ 4 * 5 < 12 * 3) ∧
    (3 * 4 < 7 * 2 ∧ 7 * 3 < 10 * 4) ∧
    (2 * 5 < 12 * 1 ∧ 12 * 7 < 30 * 5) ∧
    (3 * 21 < 86 * 1 ∧ 86 * 9 < 56 * 21) ∧
    (5 * 11 < 82 * 1 ∧ 82 * 13 < 132 * 11) ∧
    (3 * 5 < 19 * 1 ∧ 19 * 11 < 72 * 5) ∧
    (9 * 14 < 81 * 2 ∧ 81 * 7 < 66 * 14) ∧
    (6 * 4 < 5 * 5 ∧ 5 * 2 < 3 * 4) := by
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
