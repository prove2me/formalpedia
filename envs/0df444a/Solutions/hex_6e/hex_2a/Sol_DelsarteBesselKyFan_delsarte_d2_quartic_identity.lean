-- Prove2me | solution 1 for DelsarteBesselKyFan.delsarte_d2_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:19:07.351734+00:00
-- url     : https://prove2.me/submissions/f736d52b-08c8-4592-8515-cde85b67c053

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem solution (u : Int) :
    2 + 11 * (u * u) - 4 * (u * u * u * u) - 9 * u =
      (1 - u) * ((2 * u - 1) * (2 * u - 1)) * (u + 2) := by
  have p1 : (2 * u - 1) * (2 * u - 1) = 4 * (u * u) - 4 * u + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.one_mul]
    have h1 : 2 * u * (2 * u) = 4 * (u * u) := by
      rw [Int.mul_assoc 2 u (2 * u), Int.mul_left_comm u 2 u, ← Int.mul_assoc 2 2 (u * u)]; rfl
    rw [h1]; omega
  have p2 : (1 - u) * (4 * (u * u) - 4 * u + 1) =
      1 - 5 * u + 8 * (u * u) - 4 * (u * u * u) := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
    have h1 : u * (4 * (u * u)) = 4 * (u * u * u) := by
      rw [Int.mul_left_comm u 4 (u * u), ← Int.mul_assoc u u u]
    have h2 : u * (4 * u) = 4 * (u * u) := Int.mul_left_comm u 4 u
    rw [h1, h2]; omega
  have p3 : (1 - 5 * u + 8 * (u * u) - 4 * (u * u * u)) * (u + 2) =
      2 - 9 * u + 11 * (u * u) - 4 * (u * u * u * u) := by
    rw [Int.mul_add, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    have a1 : 5 * u * u = 5 * (u * u) := Int.mul_assoc 5 u u
    have a2 : 8 * (u * u) * u = 8 * (u * u * u) := Int.mul_assoc 8 (u * u) u
    have a3 : 4 * (u * u * u) * u = 4 * (u * u * u * u) := Int.mul_assoc 4 (u * u * u) u
    have a4 : 5 * u * 2 = 10 * u := by rw [Int.mul_comm (5 * u) 2, ← Int.mul_assoc 2 5 u]; rfl
    have a5 : 8 * (u * u) * 2 = 16 * (u * u) := by
      rw [Int.mul_comm (8 * (u * u)) 2, ← Int.mul_assoc 2 8 (u * u)]; rfl
    have a6 : 4 * (u * u * u) * 2 = 8 * (u * u * u) := by
      rw [Int.mul_comm (4 * (u * u * u)) 2, ← Int.mul_assoc 2 4 (u * u * u)]; rfl
    rw [a1, a2, a3, a4, a5, a6]; omega
  rw [p1, p2, p3]
  omega
