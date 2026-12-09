-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_amgm_cube_raw
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:30:25.441238+00:00
-- url     : https://prove2.me/submissions/411e40ac-7dfc-4cf1-b7cf-3b698b57b860

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ

open ParityPackingRigidityCore

theorem solution (A B : Nat) :
    27 * (A * (B * B)) ≤ (A + 2 * B) * (A + 2 * B) * (A + 2 * B) := by
  have hexp : (A + 2 * B) * (A + 2 * B) * (A + 2 * B) =
      A * A * A + 6 * (A * A * B) + 12 * (A * (B * B)) + 8 * (B * B * B) := by
    have hsq : (A + 2 * B) * (A + 2 * B) = A * A + 4 * (A * B) + 4 * (B * B) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : A * (2 * B) = 2 * (A * B) := Nat.mul_left_comm A 2 B
      have c2 : (2 * B) * A = 2 * (A * B) := by rw [Nat.mul_comm (2 * B) A, Nat.mul_left_comm]
      have c3 : (2 * B) * (2 * B) = 4 * (B * B) := by
        calc (2 * B) * (2 * B) = 2 * (B * (2 * B)) := Nat.mul_assoc 2 B (2 * B)
          _ = 2 * (2 * (B * B)) := by rw [Nat.mul_left_comm B 2 B]
          _ = 4 * (B * B) := by rw [← Nat.mul_assoc]
      omega
    rw [hsq, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have t1 : (A * A) * (2 * B) = 2 * (A * A * B) := Nat.mul_left_comm (A * A) 2 B
    have t2 : 4 * (A * B) * A = 4 * (A * A * B) := by
      calc 4 * (A * B) * A = 4 * ((A * B) * A) := Nat.mul_assoc 4 (A * B) A
        _ = 4 * (A * (A * B)) := by rw [Nat.mul_comm (A * B) A]
        _ = 4 * (A * A * B) := by rw [← Nat.mul_assoc A A B]
    have t3 : 4 * (A * B) * (2 * B) = 8 * (A * (B * B)) := by
      calc 4 * (A * B) * (2 * B) = 4 * ((A * B) * (2 * B)) := Nat.mul_assoc _ _ _
        _ = 4 * (2 * ((A * B) * B)) := by rw [Nat.mul_left_comm (A * B) 2 B]
        _ = 8 * (A * (B * B)) := by rw [← Nat.mul_assoc 4 2, Nat.mul_assoc A B B]
    have t4 : 4 * (B * B) * A = 4 * (A * (B * B)) := by
      rw [Nat.mul_assoc 4 (B * B) A, Nat.mul_comm (B * B) A]
    have t5 : 4 * (B * B) * (2 * B) = 8 * (B * B * B) := by
      calc 4 * (B * B) * (2 * B) = 4 * ((B * B) * (2 * B)) := Nat.mul_assoc _ _ _
        _ = 4 * (2 * (B * B * B)) := by rw [Nat.mul_left_comm (B * B) 2 B]
        _ = 8 * (B * B * B) := by rw [← Nat.mul_assoc]
    rw [t1, t2, t3, t4, t5]
    omega
  rw [hexp]
  -- Prove 15 * (A * B^2) <= A^3 + 6 * A^2 * B + 8 * B^3 by writing |A - B| = d
  by_cases h : A ≤ B
  · have hd : ∃ d, B = A + d := ⟨B - A, by omega⟩
    rcases hd with ⟨d, rfl⟩
    have hB2 : (A + d) * (A + d) = A * A + 2 * (A * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : d * A = A * d := Nat.mul_comm d A
      omega
    have hB3 : (A + d) * (A + d) * (A + d) =
        A * A * A + 3 * (A * A * d) + 3 * (A * (d * d)) + d * d * d := by
      rw [hB2, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have c1 : 2 * (A * d) * A = 2 * (A * A * d) := by
        calc 2 * (A * d) * A = 2 * (A * (A * d)) := by rw [Nat.mul_assoc, Nat.mul_comm (A * d) A]
          _ = 2 * (A * A * d) := by rw [← Nat.mul_assoc A A d]
      have c2 : 2 * (A * d) * d = 2 * (A * (d * d)) := by
        rw [Nat.mul_assoc 2 (A * d) d, Nat.mul_assoc A d d]
      have c3 : (d * d) * A = A * (d * d) := Nat.mul_comm _ _
      rw [c1, c2, c3]
      omega
    have hAB2 : A * ((A + d) * (A + d)) = A * A * A + 2 * (A * A * d) + A * (d * d) := by
      rw [hB2, Nat.mul_add, Nat.mul_add]
      have c1 : A * (2 * (A * d)) = 2 * (A * A * d) := by
        rw [Nat.mul_left_comm A 2 (A * d), ← Nat.mul_assoc A A d]
      have c0 : A * (A * A) = A * A * A := (Nat.mul_assoc A A A).symm
      rw [c1, c0]
    have hA2B : A * A * (A + d) = A * A * A + A * A * d := Nat.mul_add (A * A) A d
    rw [hB3, hAB2, hA2B]
    omega
  · have hd : ∃ d, A = B + d := ⟨A - B, by omega⟩
    rcases hd with ⟨d, rfl⟩
    have hA2 : (B + d) * (B + d) = B * B + 2 * (B * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have hc : d * B = B * d := Nat.mul_comm d B
      omega
    have hA3 : (B + d) * (B + d) * (B + d) =
        B * B * B + 3 * (B * B * d) + 3 * (B * (d * d)) + d * d * d := by
      rw [hA2, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have c1 : 2 * (B * d) * B = 2 * (B * B * d) := by
        calc 2 * (B * d) * B = 2 * (B * (B * d)) := by rw [Nat.mul_assoc, Nat.mul_comm (B * d) B]
          _ = 2 * (B * B * d) := by rw [← Nat.mul_assoc B B d]
      have c2 : 2 * (B * d) * d = 2 * (B * (d * d)) := by
        rw [Nat.mul_assoc 2 (B * d) d, Nat.mul_assoc B d d]
      have c3 : (d * d) * B = B * (d * d) := Nat.mul_comm _ _
      rw [c1, c2, c3]
      omega
    have hA2B : (B + d) * (B + d) * B = B * B * B + 2 * (B * B * d) + B * (d * d) := by
      rw [hA2, Nat.add_mul, Nat.add_mul]
      have c1 : 2 * (B * d) * B = 2 * (B * B * d) := by
        calc 2 * (B * d) * B = 2 * (B * (B * d)) := by rw [Nat.mul_assoc, Nat.mul_comm (B * d) B]
          _ = 2 * (B * B * d) := by rw [← Nat.mul_assoc B B d]
      have c2 : d * d * B = B * (d * d) := Nat.mul_comm _ _
      rw [c1, c2]
    have hAB2 : (B + d) * (B * B) = B * B * B + B * B * d := by
      rw [Nat.add_mul, Nat.mul_comm d (B * B), ← Nat.mul_assoc B B B]
    rw [hA3, hA2B, hAB2]
    omega
