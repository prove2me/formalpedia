-- Prove2me | solution 3 for QuantumEpigenetics.T26_zeno_rebirth_exact_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.630028+00:00
-- url     : https://prove2.me/submissions/69f1e09e-3ae3-45d8-aa16-380f8a8b684a

import Mathlib
theorem solution :
    let kappa := (64 : Int)
    let delta := (21 : Int)
    let omega := (12 : Int)
    let g := (25 : Int)
    let m := kappa / 2 - delta
    let y20 := (-3 : Int)
    let z20 := (4 : Int)
    let s := (9 : Int)
    (0 < m ∧ m < omega) ∧
    (2 * m * m < m * m + omega * omega ∧ m * m + omega * omega < m * g) ∧
    ((s - g) * y20 - omega * z20 = 0 ∧ s * z20 + omega * y20 = 0) ∧
    (16 * (y20 * y20 + z20 * z20) = 400 ∧ 16 * (s + delta) = 8 * kappa * 15 / 16) := by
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
