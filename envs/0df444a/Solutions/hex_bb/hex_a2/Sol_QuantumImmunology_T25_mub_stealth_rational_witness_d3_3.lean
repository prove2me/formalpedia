-- Prove2me | solution 3 for QuantumImmunology.T25_mub_stealth_rational_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.825927+00:00
-- url     : https://prove2.me/submissions/afeb56c9-96d4-4c32-ab6d-4805a9305147

import Mathlib
theorem solution :
    let alpha := (3 : Int)
    let g := (2 : Int)
    let d := (3 : Int)
    let p3 := (2 : Int) -- p = 2/3
    d * alpha * (p3 * p3) - 3 * d * (alpha - g) * p3 - 9 * g = 0 := by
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
