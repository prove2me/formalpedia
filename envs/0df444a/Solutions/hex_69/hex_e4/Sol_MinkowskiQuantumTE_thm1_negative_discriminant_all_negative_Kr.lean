-- Prove2me | solution 1 for MinkowskiQuantumTE.thm1_negative_discriminant_all_negative_Kr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:26:21.724053+00:00
-- url     : https://prove2.me/submissions/2496d507-b817-4565-944c-a173ba5ab6e4

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution (r : Int) (hr : r ≥ 3) :
    let t := r - 3
    let lhs := (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1)) * (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1))
    let rhs := 8 * ((r - 1) * (r - 1) - 1) * (r - 1) * (r - 2)
    lhs < rhs ∧
    rhs - lhs = 48 + 136 * t + 127 * (t * t) + 50 * (t * t * t) + 7 * (t * t * t * t) := by
  have ht : r - 3 ≥ 0 := by omega
  have hId :
      8 * ((r - 1) * (r - 1) - 1) * (r - 1) * (r - 2)
      - (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1)) * (r * (r - 1) + 2 - 2 * (r - 1) * (r - 1))
      = 48 + 136 * (r - 3) + 127 * ((r - 3) * (r - 3))
        + 50 * ((r - 3) * (r - 3) * (r - 3))
        + 7 * ((r - 3) * (r - 3) * (r - 3) * (r - 3)) := by
    have hsub : r = (r - 3) + 3 := by omega
    generalize r - 3 = u at *
    subst hsub
    have ha : (u + 3) * ((u + 3) - 1) + 2 - 2 * ((u + 3) - 1) * ((u + 3) - 1) = -(u * u + 3 * u) := by
      have e1 : (u + 3) - 1 = u + 2 := by omega
      rw [e1]
      have e2 : (u + 3) * (u + 2) = u * u + 5 * u + 6 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
      have e3 : 2 * (u + 2) * (u + 2) = 2 * (u * u) + 8 * u + 8 := by
        rw [Int.mul_assoc 2 (u + 2) (u + 2)]
        have sq : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
        rw [sq]; omega
      omega
    have hb : ((u + 3) - 1) * ((u + 3) - 1) - 1 = u * u + 4 * u + 3 := by
      have e1 : (u + 3) - 1 = u + 2 := by omega
      rw [e1, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hc : ((u + 3) - 1) * ((u + 3) - 2) = u * u + 3 * u + 2 := by
      have e1 : (u + 3) - 1 = u + 2 := by omega
      have e2 : (u + 3) - 2 = u + 1 := by omega
      rw [e1, e2, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hlhs : (-(u * u + 3 * u)) * (-(u * u + 3 * u)) = u * u * u * u + 6 * (u * u * u) + 9 * (u * u) := by
      rw [Int.neg_mul_neg, Int.add_mul, Int.mul_add, Int.mul_add]
      have p1 : u * u * (u * u) = u * u * u * u := (Int.mul_assoc (u * u) u u).symm
      have p2 : u * u * (3 * u) = 3 * (u * u * u) := Int.mul_left_comm (u * u) 3 u
      have p3 : 3 * u * (u * u) = 3 * (u * u * u) := by
        rw [Int.mul_assoc 3 u (u * u), Int.mul_assoc u u u]
      have p4 : 3 * u * (3 * u) = 9 * (u * u) := by
        rw [Int.mul_assoc 3 u (3 * u), Int.mul_left_comm u 3 u, ← Int.mul_assoc 3 3 (u * u)]; rfl
      omega
    have hrhs : 8 * (u * u + 4 * u + 3) * (u * u + 3 * u + 2)
        = 8 * (u * u * u * u) + 56 * (u * u * u) + 136 * (u * u) + 136 * u + 48 := by
      have p0 : (u * u + 4 * u + 3) * (u * u + 3 * u + 2)
          = u * u * u * u + 7 * (u * u * u) + 17 * (u * u) + 17 * u + 6 := by
        rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have q1 : u * u * (u * u) = u * u * u * u := (Int.mul_assoc (u * u) u u).symm
        have q2 : u * u * (3 * u) = 3 * (u * u * u) := Int.mul_left_comm (u * u) 3 u
        have q3 : u * u * 2 = 2 * (u * u) := Int.mul_comm (u * u) 2
        have q4 : 4 * u * (u * u) = 4 * (u * u * u) := by
          rw [Int.mul_assoc 4 u (u * u), Int.mul_assoc u u u]
        have q5 : 4 * u * (3 * u) = 12 * (u * u) := by
          rw [Int.mul_assoc 4 u (3 * u), Int.mul_left_comm u 3 u, ← Int.mul_assoc 4 3 (u * u)]; rfl
        have q6 : 4 * u * 2 = 8 * u := by rw [Int.mul_comm (4 * u) 2, ← Int.mul_assoc 2 4 u]; rfl
        have q8 : 3 * (3 * u) = 9 * u := by rw [← Int.mul_assoc 3 3 u]; rfl
        omega
      rw [Int.mul_assoc 8 (u * u + 4 * u + 3) (u * u + 3 * u + 2), p0]
      omega
    have hL : ((u + 3) * ((u + 3) - 1) + 2 - 2 * ((u + 3) - 1) * ((u + 3) - 1)) *
              ((u + 3) * ((u + 3) - 1) + 2 - 2 * ((u + 3) - 1) * ((u + 3) - 1))
              = u * u * u * u + 6 * (u * u * u) + 9 * (u * u) := by
      rw [ha, hlhs]
    have hR : 8 * (((u + 3) - 1) * ((u + 3) - 1) - 1) * ((u + 3) - 1) * ((u + 3) - 2)
              = 8 * (u * u * u * u) + 56 * (u * u * u) + 136 * (u * u) + 136 * u + 48 := by
      rw [Int.mul_assoc (8 * (((u + 3) - 1) * ((u + 3) - 1) - 1)) ((u + 3) - 1) ((u + 3) - 2), hb, hc, hrhs]
    omega
  refine ⟨?_, hId⟩
  have h2 : 0 ≤ (r - 3) * (r - 3) := Int.mul_nonneg ht ht
  have h3 : 0 ≤ (r - 3) * (r - 3) * (r - 3) := Int.mul_nonneg h2 ht
  have h4 : 0 ≤ (r - 3) * (r - 3) * (r - 3) * (r - 3) := Int.mul_nonneg h3 ht
  omega
