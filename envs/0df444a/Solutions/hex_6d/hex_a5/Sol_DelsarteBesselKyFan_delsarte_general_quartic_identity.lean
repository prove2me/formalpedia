-- Prove2me | solution 1 for DelsarteBesselKyFan.delsarte_general_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:19:24.196368+00:00
-- url     : https://prove2.me/submissions/7c3f363e-f4f2-4b22-b04c-d330a39cc294

import Definitions.hex_09.hex_db.Def_DelsarteBesselKyFanCore_9X9RAH

open DelsarteBesselKyFan

theorem solution (u u0 : Int) :
    u0 * u0 * (1 + 2 * u0) + (1 + 2 * u0 + 3 * (u0 * u0)) * (u * u) - u * u * u * u -
        2 * u0 * ((1 + u0) * (1 + u0)) * u =
      (1 - u) * ((u - u0) * (u - u0)) * (u + 1 + 2 * u0) := by
  have q1 : (1 - u) * (u + 1 + 2 * u0) = (1 + 2 * u0) - 2 * u0 * u - u * u := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_add, Int.mul_one]
    have h1 : u * (2 * u0) = 2 * u0 * u := Int.mul_comm u (2 * u0)
    rw [h1]; omega
  have q2 : (u - u0) * (u - u0) = u * u - 2 * u0 * u + u0 * u0 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : u * u0 = u0 * u := Int.mul_comm u u0
    have h2 : 2 * u0 * u = 2 * (u0 * u) := Int.mul_assoc 2 u0 u
    rw [h1, h2]; omega
  have q3 : (1 + u0) * (1 + u0) = 1 + 2 * u0 + u0 * u0 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  have reorder : (1 - u) * ((u - u0) * (u - u0)) * (u + 1 + 2 * u0) =
      ((1 - u) * (u + 1 + 2 * u0)) * ((u - u0) * (u - u0)) := by
    rw [Int.mul_right_comm]
  rw [reorder, q1, q2, q3]
  -- Expand ((1 + 2*u0) - 2*u0*u - u^2) * (u^2 - 2*u0*u + u0^2)
  have rhs_exp : ((1 + 2 * u0) - 2 * u0 * u - u * u) * (u * u - 2 * u0 * u + u0 * u0) =
      ((1 + 2 * u0) * (u * u) - (1 + 2 * u0) * (2 * u0 * u) + (1 + 2 * u0) * (u0 * u0)) -
      (2 * u0 * u * (u * u) - 2 * u0 * u * (2 * u0 * u) + 2 * u0 * u * (u0 * u0)) -
      (u * u * (u * u) - u * u * (2 * u0 * u) + u * u * (u0 * u0)) := by
    rw [Int.sub_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
  rw [rhs_exp]
  -- Normalize all monomials in (u, u0)
  have m1 : (1 + 2 * u0) * (2 * u0 * u) = 2 * u0 * u + 4 * (u0 * u0 * u) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc 2 u0 (2 * u0 * u),
        ← Int.mul_assoc u0 (2 * u0) u, Int.mul_left_comm u0 2 u0,
        Int.mul_assoc 2 (u0 * u0) u, ← Int.mul_assoc 2 2 (u0 * u0 * u)]; rfl
  have m2 : (1 + 2 * u0) * (u0 * u0) = u0 * u0 * (1 + 2 * u0) := Int.mul_comm _ _
  have m3 : 2 * u0 * u * (u * u) = 2 * u0 * (u * u * u) := by
    rw [Int.mul_assoc (2 * u0) u (u * u), ← Int.mul_assoc u u u]
  have m4 : 2 * u0 * u * (2 * u0 * u) = 4 * (u0 * u0 * (u * u)) := by
    rw [Int.mul_assoc (2 * u0) u (2 * u0 * u), Int.mul_left_comm u (2 * u0) u,
        ← Int.mul_assoc (2 * u0) (2 * u0) (u * u)]
    have k : (2 * u0) * (2 * u0) = 4 * (u0 * u0) := by
      rw [Int.mul_assoc 2 u0 (2 * u0), Int.mul_left_comm u0 2 u0, ← Int.mul_assoc 2 2 (u0 * u0)]; rfl
    rw [k, Int.mul_assoc 4 (u0 * u0) (u * u)]
  have m5 : 2 * u0 * u * (u0 * u0) = 2 * (u0 * u0 * u0 * u) := by
    rw [Int.mul_assoc 2 u0 u, Int.mul_assoc 2 (u0 * u) (u0 * u0),
        Int.mul_comm (u0 * u) (u0 * u0), Int.mul_assoc (u0 * u0) u0 u]
  have m6 : u * u * (u * u) = u * u * u * u := (Int.mul_assoc (u * u) u u).symm
  have m7 : u * u * (2 * u0 * u) = 2 * u0 * (u * u * u) := by
    rw [Int.mul_left_comm (u * u) (2 * u0) u]
  have m8 : u * u * (u0 * u0) = u0 * u0 * (u * u) := Int.mul_comm _ _
  have l1 : (1 + 2 * u0 + 3 * (u0 * u0)) * (u * u) =
      (1 + 2 * u0) * (u * u) + 3 * (u0 * u0 * (u * u)) := by
    rw [Int.add_mul, Int.mul_assoc 3 (u0 * u0) (u * u)]
  have l2 : 2 * u0 * (1 + 2 * u0 + u0 * u0) * u =
      2 * u0 * u + 4 * (u0 * u0 * u) + 2 * (u0 * u0 * u0 * u) := by
    rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.add_mul, Int.add_mul]
    have s1 : 2 * u0 * (2 * u0) * u = 4 * (u0 * u0 * u) := by
      rw [Int.mul_assoc 2 u0 (2 * u0), Int.mul_left_comm u0 2 u0, ← Int.mul_assoc 2 2 (u0 * u0),
          Int.mul_assoc (2 * 2) (u0 * u0) u]; rfl
    have s2 : 2 * u0 * (u0 * u0) * u = 2 * (u0 * u0 * u0 * u) := by
      rw [Int.mul_assoc 2 u0 (u0 * u0), ← Int.mul_assoc u0 u0 u0, Int.mul_assoc 2 (u0 * u0 * u0) u]
    rw [s1, s2]
  rw [m1, m2, m3, m4, m5, m6, m7, m8, l1, l2]
  omega
