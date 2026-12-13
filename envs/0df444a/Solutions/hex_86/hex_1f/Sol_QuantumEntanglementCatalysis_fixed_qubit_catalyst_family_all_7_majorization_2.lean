-- Prove2me | solution 2 for QuantumEntanglementCatalysis.fixed_qubit_catalyst_family_all_7_majorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.650923+00:00
-- url     : https://prove2.me/submissions/b5c8ce37-80ac-419e-ae8b-9c72d108b6b8

import Mathlib
theorem solution (a b : Int) (ha : 0 < a) :
    let p1c1 := 100 * b - 510 * a; let p1c2 := 60 * b - 306 * a
    let p2c1 := 215 * a; let p3c1 := 190 * a
    let p2c2 := 129 * a; let p3c2 := 114 * a; let p4c1 := 105 * a
    let q1c1 := 100 * b - 500 * a; let q1c2 := 60 * b - 300 * a
    let q2c1 := 200 * a; let q3c1 := 200 * a
    let q2c2 := 120 * a; let q3c2 := 120 * a; let q4c1 := 100 * a
    (q1c1 - p1c1 = 10 * a) ∧
    ((q1c1 + q1c2) - (p1c1 + p1c2) = 16 * a) ∧
    ((q1c1 + q1c2 + q2c1) - (p1c1 + p1c2 + p2c1) = a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1) - (p1c1 + p1c2 + p2c1 + p3c1) = 11 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2) = 2 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2 + q3c2) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2 + p3c2) = 8 * a) ∧
    ((q1c1 + q1c2 + q2c1 + q3c1 + q2c2 + q3c2 + q4c1) - (p1c1 + p1c2 + p2c1 + p3c1 + p2c2 + p3c2 + p4c1) = 3 * a) ∧
    0 < a := by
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
