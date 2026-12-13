-- Prove2me | solution 2 for QuantumEcology.T19_witness_resource_positivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:53.082867+00:00
-- url     : https://prove2.me/submissions/a61fc85f-8aad-4106-b7e5-8d40d3a560e8

import Mathlib
theorem solution :
    let r0_10 : Int := (10 + 11 + 12 + 13) / 2
    let Sx_10 : Int := 10 + 11 - 12 - 13
    let Sy_10 : Int := 10 - 11 + 12 - 13
    let Sz_10 : Int := 10 - 11 - 12 + 13
    r0_10 = 23 ∧ Sx_10 = -4 ∧ Sy_10 = -2 ∧ Sz_10 = 0 ∧
    4 * (r0_10 * r0_10) - 3 * (Sx_10 * Sx_10 + Sy_10 * Sy_10 + Sz_10 * Sz_10) = 2056 := by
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
