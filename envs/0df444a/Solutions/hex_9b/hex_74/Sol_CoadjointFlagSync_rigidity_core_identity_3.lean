-- Prove2me | solution 3 for CoadjointFlagSync.rigidity_core_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:50:16.816933+00:00
-- url     : https://prove2.me/submissions/79749007-d1d9-4c94-b36f-d00729cb7954

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (A B u v : Int) :
    8 * (u * A) * (v * B) - 4 * (u * u * A * B + v * v * B * A)
      = -4 * B * A * ((u - v) * (u - v)) := by
  have eq1 : 8 * (u * A) * (v * B) = 8 * (B * A * (u * v)) := by
    have a1 : (u * A) * (v * B) = (B * A) * (u * v) := by
      rw [Int.mul_assoc u A (v * B), ← Int.mul_assoc A v B,
          Int.mul_comm A v, Int.mul_assoc v A B, Int.mul_comm A B,
          ← Int.mul_assoc u v (B * A), Int.mul_comm (u * v) (B * A)]
    rw [Int.mul_assoc 8 (u * A) (v * B), a1]
  have eq2 : u * u * A * B = B * A * (u * u) := by
    rw [Int.mul_assoc (u * u) A B, Int.mul_comm A B, Int.mul_comm (u * u) (B * A)]
  have eq3 : v * v * B * A = B * A * (v * v) := by
    rw [Int.mul_assoc (v * v) B A, Int.mul_comm (v * v) (B * A)]
  have eq4 : -4 * B * A * ((u - v) * (u - v))
      = -4 * (B * A * ((u - v) * (u - v))) := by
    rw [Int.mul_assoc (-4) B A, Int.mul_assoc (-4) (B * A)]
  have eq5 : B * A * ((u - v) * (u - v))
      = B * A * (u * u) - 2 * (B * A * (u * v)) + B * A * (v * v) := by
    have hsq : (u - v) * (u - v) = u * u - 2 * (u * v) + v * v := by
      simp only [Int.sub_mul, Int.mul_sub]
      have hvu : v * u = u * v := Int.mul_comm v u
      rw [hvu]
      omega
    rw [hsq, Int.mul_add, Int.mul_sub]
    have h2 : B * A * (2 * (u * v)) = 2 * (B * A * (u * v)) := by
      rw [← Int.mul_assoc (B * A) 2 (u * v), Int.mul_comm (B * A) 2, Int.mul_assoc]
    rw [h2]
  rw [eq1, eq2, eq3, eq4, eq5]
  omega
