-- Prove2me | solution 1 for DelsarteBesselKyFan.delsarte_harmonic_coefficients_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:19:41.067455+00:00
-- url     : https://prove2.me/submissions/54dbfaa7-80a8-4632-b260-475030b25cc8

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem solution (u0 : Int) :
    (4 * (u0 * u0 * (1 + 2 * u0)) + 2 * (1 + 2 * u0 + 3 * (u0 * u0)) - 1 - (1 - 2 * (u0 * u0)) =
      4 * u0 * (1 + u0) * (1 + 2 * u0)) ∧
    (2 * (1 + u0) * (1 + 2 * u0) - (2 + 3 * u0) = u0 * (3 + 4 * u0)) := by
  constructor
  · have lhs : 4 * (u0 * u0 * (1 + 2 * u0)) = 4 * (u0 * u0) + 8 * (u0 * u0 * u0) := by
      rw [Int.mul_add, Int.mul_one, Int.mul_add]
      have h : 4 * (u0 * u0 * (2 * u0)) = 8 * (u0 * u0 * u0) := by
        rw [Int.mul_left_comm (u0 * u0) 2 u0, ← Int.mul_assoc 4 2 (u0 * u0 * u0)]; rfl
      rw [h]
    have rhs : 4 * u0 * (1 + u0) * (1 + 2 * u0) = 4 * u0 + 12 * (u0 * u0) + 8 * (u0 * u0 * u0) := by
      have p1 : (1 + u0) * (1 + 2 * u0) = 1 + 3 * u0 + 2 * (u0 * u0) := by
        rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_left_comm u0 2 u0]; omega
      rw [Int.mul_assoc (4 * u0) (1 + u0) (1 + 2 * u0), p1, Int.mul_add, Int.mul_add, Int.mul_one]
      have a1 : 4 * u0 * (3 * u0) = 12 * (u0 * u0) := by
        rw [Int.mul_assoc 4 u0 (3 * u0), Int.mul_left_comm u0 3 u0, ← Int.mul_assoc 4 3 (u0 * u0)]; rfl
      have a2 : 4 * u0 * (2 * (u0 * u0)) = 8 * (u0 * u0 * u0) := by
        rw [Int.mul_assoc 4 u0 (2 * (u0 * u0)), Int.mul_left_comm u0 2 (u0 * u0),
            ← Int.mul_assoc 4 2 (u0 * (u0 * u0)), ← Int.mul_assoc u0 u0 u0]; rfl
      rw [a1, a2]
    rw [lhs, rhs]
    omega
  · have p1 : (1 + u0) * (1 + 2 * u0) = 1 + 3 * u0 + 2 * (u0 * u0) := by
      rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_left_comm u0 2 u0]; omega
    have p2 : u0 * (3 + 4 * u0) = 3 * u0 + 4 * (u0 * u0) := by
      rw [Int.mul_add, Int.mul_comm u0 3, Int.mul_left_comm u0 4 u0]
    rw [Int.mul_assoc 2 (1 + u0) (1 + 2 * u0), p1, p2]
    omega
