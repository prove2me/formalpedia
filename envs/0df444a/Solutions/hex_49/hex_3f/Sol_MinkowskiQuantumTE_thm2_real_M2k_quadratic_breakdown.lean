-- Prove2me | solution 1 for MinkowskiQuantumTE.thm2_real_M2k_quadratic_breakdown
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:26:38.483088+00:00
-- url     : https://prove2.me/submissions/69071df2-96ad-42fc-a1e6-0362ff6e6501

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution (k : Int) (hk : k ≥ 2) :
    let u := k - 2
    let lhs := (4 * k * k - 3 * k) * (4 * k * k - 3 * k)
    let rhs := 8 * k * k * k - 15 * k * k + 8 * k
    rhs < lhs ∧
    lhs - rhs = 80 + 216 * u + 216 * (u * u) + 96 * (u * u * u) + 16 * (u * u * u * u) := by
  have hu : k - 2 ≥ 0 := by omega
  have hId :
      (4 * k * k - 3 * k) * (4 * k * k - 3 * k) - (8 * k * k * k - 15 * k * k + 8 * k)
      = 80 + 216 * (k - 2) + 216 * ((k - 2) * (k - 2))
        + 96 * ((k - 2) * (k - 2) * (k - 2))
        + 16 * ((k - 2) * (k - 2) * (k - 2) * (k - 2)) := by
    have hsub : k = (k - 2) + 2 := by omega
    generalize k - 2 = u at *
    subst hsub
    have hk2 : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hk3 : (u + 2) * (u + 2) * (u + 2) = u * u * u + 6 * (u * u) + 12 * u + 8 := by
      rw [hk2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      have q1 : u * u * 2 = 2 * (u * u) := Int.mul_comm (u * u) 2
      have q2 : 4 * u * u = 4 * (u * u) := Int.mul_assoc 4 u u
      have q3 : 4 * u * 2 = 8 * u := by rw [Int.mul_comm (4 * u) 2, ← Int.mul_assoc 2 4 u]; rfl
      omega
    have ha : 4 * (u + 2) * (u + 2) - 3 * (u + 2) = 4 * (u * u) + 13 * u + 10 := by
      rw [Int.mul_assoc 4 (u + 2) (u + 2), hk2]; omega
    have hlhs : (4 * (u * u) + 13 * u + 10) * (4 * (u * u) + 13 * u + 10)
        = 16 * (u * u * u * u) + 104 * (u * u * u) + 249 * (u * u) + 260 * u + 100 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
      have q1 : 4 * (u * u) * (4 * (u * u)) = 16 * (u * u * u * u) := by
        rw [Int.mul_assoc 4 (u * u) (4 * (u * u)), Int.mul_left_comm (u * u) 4 (u * u),
            ← Int.mul_assoc 4 4 ((u * u) * (u * u)), ← Int.mul_assoc (u * u) u u]; rfl
      have q2 : 4 * (u * u) * (13 * u) = 52 * (u * u * u) := by
        rw [Int.mul_assoc 4 (u * u) (13 * u), Int.mul_left_comm (u * u) 13 u, ← Int.mul_assoc 4 13 (u * u * u)]; rfl
      have q3 : 4 * (u * u) * 10 = 40 * (u * u) := by
        rw [Int.mul_comm (4 * (u * u)) 10, ← Int.mul_assoc 10 4 (u * u)]; rfl
      have q4 : 13 * u * (4 * (u * u)) = 52 * (u * u * u) := by
        rw [Int.mul_assoc 13 u (4 * (u * u)), Int.mul_left_comm u 4 (u * u),
            ← Int.mul_assoc 13 4 (u * (u * u)), Int.mul_assoc u u u]; rfl
      have q5 : 13 * u * (13 * u) = 169 * (u * u) := by
        rw [Int.mul_assoc 13 u (13 * u), Int.mul_left_comm u 13 u, ← Int.mul_assoc 13 13 (u * u)]; rfl
      have q6 : 13 * u * 10 = 130 * u := by
        rw [Int.mul_comm (13 * u) 10, ← Int.mul_assoc 10 13 u]; rfl
      have q7 : 10 * (4 * (u * u)) = 40 * (u * u) := by rw [← Int.mul_assoc 10 4 (u * u)]; rfl
      have q8 : 10 * (13 * u) = 130 * u := by rw [← Int.mul_assoc 10 13 u]; rfl
      omega
    have hrhs : 8 * (u + 2) * (u + 2) * (u + 2) - 15 * (u + 2) * (u + 2) + 8 * (u + 2)
        = 8 * (u * u * u) + 33 * (u * u) + 44 * u + 20 := by
      have p1 : 8 * (u + 2) * (u + 2) * (u + 2) = 8 * ((u + 2) * (u + 2) * (u + 2)) := by
        rw [Int.mul_assoc 8 (u + 2) (u + 2), Int.mul_assoc 8 ((u + 2) * (u + 2)) (u + 2)]
      have p2 : 15 * (u + 2) * (u + 2) = 15 * ((u + 2) * (u + 2)) := Int.mul_assoc 15 (u + 2) (u + 2)
      rw [p1, p2, hk3, hk2]; omega
    rw [ha, hlhs, hrhs]; omega
  refine ⟨?_, hId⟩
  have h2 : 0 ≤ (k - 2) * (k - 2) := Int.mul_nonneg hu hu
  have h3 : 0 ≤ (k - 2) * (k - 2) * (k - 2) := Int.mul_nonneg h2 hu
  have h4 : 0 ≤ (k - 2) * (k - 2) * (k - 2) * (k - 2) := Int.mul_nonneg h3 hu
  omega
