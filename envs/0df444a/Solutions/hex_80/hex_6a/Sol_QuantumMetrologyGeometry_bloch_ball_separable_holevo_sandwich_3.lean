-- Prove2me | solution 3 for QuantumMetrologyGeometry.bloch_ball_separable_holevo_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:34.749724+00:00
-- url     : https://prove2.me/submissions/99e6e757-65d3-4224-85e0-6682679d074a

import Mathlib
import Definitions.hex_e9.hex_f2.Def_QuantumMetrologyGeometry_8BRT3Q

open QuantumMetrologyGeometry
theorem solution (a b : Int) (ha : 0 < a) (hab : a < b) :
    9 * (3 * b + 2 * a) < 5 * (9 * b) ∧ 9 * b < 3 * (3 * b + 2 * a) := by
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
