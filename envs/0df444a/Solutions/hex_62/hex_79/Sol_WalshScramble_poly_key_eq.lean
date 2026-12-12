-- Prove2me | solution 1 for WalshScramble.poly_key_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:39:24.876426+00:00
-- url     : https://prove2.me/submissions/aede805e-89b0-4e4f-973a-97174259e505

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem solution (m : Nat) :
    (2 * m + 1) * (2 * m + 1) * (3 * m + 4) + m = 4 * ((m + 1) * (m + 1)) * (3 * m + 1) := by
  have hL : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h1 : 2 * m * (2 * m) = 4 * (m * m) := by
      calc 2 * m * (2 * m) = 2 * (m * (2 * m)) := Nat.mul_assoc 2 m (2 * m)
        _ = 2 * (2 * (m * m)) := by rw [Nat.mul_left_comm m 2 m]
        _ = 4 * (m * m) := by rw [← Nat.mul_assoc]
    omega
  have hR : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  rw [hL, hR]
  have c_mul : ∀ a b : Nat, a * (m * m) * (b * m) = (a * b) * (m * m * m) := by
    intro a b
    calc a * (m * m) * (b * m)
        = a * ((m * m) * (b * m)) := Nat.mul_assoc _ _ _
      _ = a * (b * (m * m * m)) := by rw [Nat.mul_left_comm (m * m) b m]
      _ = (a * b) * (m * m * m) := (Nat.mul_assoc a b _).symm
  have c_mul2 : ∀ a b : Nat, a * m * (b * m) = (a * b) * (m * m) := by
    intro a b
    calc a * m * (b * m)
        = a * (m * (b * m)) := Nat.mul_assoc _ _ _
      _ = a * (b * (m * m)) := by rw [Nat.mul_left_comm m b m]
      _ = (a * b) * (m * m) := (Nat.mul_assoc a b _).symm
  have hA : (4 * (m * m) + 4 * m + 1) * (3 * m + 4) =
            12 * (m * m * m) + 28 * (m * m) + 19 * m + 4 := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
    have h1 := c_mul 4 3
    have h2 : 4 * (m * m) * 4 = 16 * (m * m) := by
      rw [Nat.mul_comm (4 * (m * m)) 4, ← Nat.mul_assoc]
    have h3 := c_mul2 4 3
    have h4 : 4 * m * 4 = 16 * m := by
      rw [Nat.mul_comm (4 * m) 4, ← Nat.mul_assoc]
    omega
  have hB : 4 * (m * m + 2 * m + 1) * (3 * m + 1) =
            12 * (m * m * m) + 28 * (m * m) + 20 * m + 4 := by
    have h4 : 4 * (m * m + 2 * m + 1) = 4 * (m * m) + 8 * m + 4 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have h42 : 4 * (2 * m) = 8 * m := by rw [← Nat.mul_assoc]
      omega
    rw [h4, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add,
        Nat.mul_one, Nat.mul_one]
    have h1 := c_mul 4 3
    have h3 := c_mul2 8 3
    have h5 : 4 * (3 * m) = 12 * m := by rw [← Nat.mul_assoc]
    omega
  omega
