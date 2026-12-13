-- Prove2me | solution 2 for QuadraturePeanoGrussEuler.four_point_refinement_chain_partition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:01.858579+00:00
-- url     : https://prove2.me/submissions/93502e4b-04f6-47ac-a994-121b1bdeb1a8

import Mathlib
import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler
theorem solution (M I T : Int)
    (hMI : M ≤ I) (hIS : 3 * I ≤ 2 * M + T) :
    M ≤ T ∧
    6 * M ≤ 6 * I ∧
    6 * I ≤ 4 * M + 2 * T ∧
    4 * M + 2 * T ≤ 3 * M + 3 * T ∧
    3 * M + 3 * T ≤ 6 * T ∧
    (3 * M + 3 * T) - (4 * M + 2 * T) = T - M ∧
    6 * T - (3 * M + 3 * T) = 3 * (T - M) := by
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
