-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.nine_mul_a_le_two_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:53:28.365526+00:00
-- url     : https://prove2.me/submissions/f4bc150c-130e-403d-b1c0-73c6580eb4c3

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem solution (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    9 * (a * (b + c)) ≤ 2 * ((a + b + c) * (a + b + c)) := by
  let u := b + c
  have h2a : 2 * a ≤ u := by omega
  have hdiff : 2 * ((a + u) * (a + u)) = 9 * (a * u) + (u - 2 * a) * (2 * u - a) := by
    have hu_eq : u = 2 * a + (u - 2 * a) := by omega
    generalize u - 2 * a = d at hu_eq ⊢
    rw [hu_eq]
    have h2u : 2 * (2 * a + d) - a = 3 * a + 2 * d := by omega
    rw [h2u]
    have hL : 2 * ((a + (2 * a + d)) * (a + (2 * a + d))) =
        18 * (a * a) + 12 * (a * d) + 2 * (d * d) := by
      have ha3 : a + (2 * a + d) = 3 * a + d := by omega
      rw [ha3, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add d (3 * a) d, Nat.mul_comm d (3 * a)]
      have h1 : 3 * a * (3 * a) = 9 * (a * a) := by
        rw [Nat.mul_assoc 3 a (3 * a), ← Nat.mul_assoc a 3 a, Nat.mul_comm a 3,
            Nat.mul_assoc 3 a a, ← Nat.mul_assoc 3 3 (a * a)]
      have h2 : 3 * a * d = 3 * (a * d) := Nat.mul_assoc 3 a d
      rw [h1, h2]
      omega
    have hR1 : 9 * (a * (2 * a + d)) = 18 * (a * a) + 9 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_add]
      have h1 : a * (2 * a) = 2 * (a * a) := by rw [Nat.mul_left_comm]
      rw [h1, ← Nat.mul_assoc 9 2 (a * a)]
    have hR2 : d * (3 * a + 2 * d) = 3 * (a * d) + 2 * (d * d) := by
      rw [Nat.mul_add]
      have h1 : d * (3 * a) = 3 * (a * d) := by
        rw [Nat.mul_left_comm, Nat.mul_comm d a]
      have h2 : d * (2 * d) = 2 * (d * d) := by rw [Nat.mul_left_comm]
      rw [h1, h2]
    rw [hL, hR1, hR2]
    omega
  have haS : a + b + c = a + u := by omega
  have hgoal : 9 * (a * u) ≤ 2 * ((a + u) * (a + u)) := by omega
  rw [haS]
  exact hgoal
