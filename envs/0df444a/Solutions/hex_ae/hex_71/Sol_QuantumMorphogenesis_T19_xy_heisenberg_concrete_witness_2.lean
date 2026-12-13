-- Prove2me | solution 2 for QuantumMorphogenesis.T19_xy_heisenberg_concrete_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:50.775516+00:00
-- url     : https://prove2.me/submissions/681a2787-ef51-4434-b07a-72da7c6b48dc

import Mathlib
theorem solution :
    let g : Int := 7
    let a : Int := 0
    let b : Int := 52
    let D : Int := 3
    let J : Int := 12
    let C0 := g * g - a * b
    let C1 := D * (2 * g) - J * (b - a)
    let C2 := D * D + J * J
    0 < C0 ∧ C1 < 0 ∧ 4 * C0 * C2 < C1 * C1 := by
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
