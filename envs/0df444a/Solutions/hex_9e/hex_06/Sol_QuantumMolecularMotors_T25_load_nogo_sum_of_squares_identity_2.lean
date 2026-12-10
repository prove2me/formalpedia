-- Prove2me | solution 2 for QuantumMolecularMotors.T25_load_nogo_sum_of_squares_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:19:00.285266+00:00
-- url     : https://prove2.me/submissions/c2f65ef3-7b31-4f1d-bd9f-8a253662e1a8

import Theorems.hex_27.hex_80.Thm_QuantumMolecularMotors_mul_sub_sq
import Theorems.hex_9f.hex_2a.Thm_QuantumMolecularMotors_sq_nonneg

open QuantumMolecularMotors

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * A * A - 6 * (A * A) + 4 * A + 24
      = A * ((A - 4) * (A - 4)) + 2 * ((A - 3) * (A - 3)) + 6 ∧
    0 < A * ((A - 4) * (A - 4)) + 2 * ((A - 3) * (A - 3)) + 6 := by
  rw [mul_sub_sq A 4, mul_sub_sq A 3]
  have h1 : A * (A * A - 2 * A * 4 + 4 * 4) = A * A * A - 8 * (A * A) + 16 * A := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : A * (A * A) = A * A * A := (Int.mul_assoc A A A).symm
    have c2 : A * (2 * A * 4) = 8 * (A * A) := by
      have : 2 * A * 4 = 8 * A := by omega
      rw [this, Int.mul_left_comm A 8 A]
    have c3 : A * (4 * 4) = 16 * A := by rw [Int.mul_comm A (4 * 4)]; rfl
    omega
  have h2 : 2 * (A * A - 2 * A * 3 + 3 * 3) = 2 * (A * A) - 12 * A + 18 := by
    rw [Int.mul_add, Int.mul_sub]
    have : 2 * A * 3 = 6 * A := by omega
    omega
  constructor
  · omega
  · have p1 : 0 ≤ A * ((A - 4) * (A - 4)) := Int.mul_nonneg hA (sq_nonneg (A - 4))
    have p2 : 0 ≤ 2 * ((A - 3) * (A - 3)) := Int.mul_nonneg (by omega) (sq_nonneg (A - 3))
    rw [mul_sub_sq A 4] at p1
    rw [mul_sub_sq A 3] at p2
    omega
