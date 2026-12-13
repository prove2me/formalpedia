-- Prove2me | solution 3 for QuantumEpigenetics.T30_yamanaka_collapse_witness_d3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.794611+00:00
-- url     : https://prove2.me/submissions/f16edff3-d3cb-4d98-a4ce-5d1d5593ff5a

import Mathlib
theorem solution :
    let d := (3 : Int)
    let kappa := (4 : Int)
    let delta24 := (34 : Int)
    let g24 := (3 : Int)
    (4 * (d - 1) * delta24 < d * kappa * 24) ∧
    (d * kappa * 24 < 4 * (d - 1) * (delta24 + g24)) := by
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
