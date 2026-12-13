-- Prove2me | solution 2 for AirrF40EseCriticalDimension.n5_sample_points_strictly_interior
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:23.977054+00:00
-- url     : https://prove2.me/submissions/ca2d7422-0d78-4540-ab24-95e6d8ae0256

import Mathlib
import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension
theorem solution (mu1 r : Nat)
    (hodd : mu1 % 2 = 1) (h3 : mu1 ≥ 3) (hr1 : r ≥ 1) (hrmax : 2 * r ≤ mu1 - 1) :
    0 < 2 * r - 1 ∧ 2 * r - 1 < mu1 := by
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
