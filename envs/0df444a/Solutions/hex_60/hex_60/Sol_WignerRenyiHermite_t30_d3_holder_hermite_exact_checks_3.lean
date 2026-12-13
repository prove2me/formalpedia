-- Prove2me | solution 3 for WignerRenyiHermite.t30_d3_holder_hermite_exact_checks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:19.53847+00:00
-- url     : https://prove2.me/submissions/df046ed5-1cf4-44bb-bc51-bff2fffd11b8

import Mathlib
import Definitions.hex_d1.hex_e2.Def_WignerRenyiHermiteHouseholder_8NBVZC

open WignerRenyiHermite WignerRenyiHermite.PExpr
theorem solution :
    (1 : Int) * 1 * (1 + 8) = 9 ∧
    (13 : Int) * 13 * 49 ≥ 9 * 9 * 9 * 9 ∧
    (9 : Int) * 16 * 72 ≤ 68 * 68 * 32 ∧
    (7 : Int) * 7 * 15 ≥ 9 * 9 * 4 ∧
    (9 : Int) * 16 * 32 ≤ 20 * 20 * 21 := by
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
