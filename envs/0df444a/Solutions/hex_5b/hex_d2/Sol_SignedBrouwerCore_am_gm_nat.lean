-- Prove2me | solution 1 for SignedBrouwerCore.am_gm_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:37:46.762387+00:00
-- url     : https://prove2.me/submissions/e4b5005a-71c7-40b6-b878-e35d3c0c2c9a

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution (x y : Nat) : 2 * x * y ≤ x * x + y * y := by
  by_cases h : x ≤ y
  · have hd : y = x + (y - x) := (Nat.add_sub_of_le h).symm
    have h1 : 2 * x * (x + (y - x)) = 2 * (x * x) + 2 * (x * (y - x)) := by
      rw [Nat.mul_add]
      have a1 : 2 * x * x = 2 * (x * x) := Nat.mul_assoc 2 x x
      have a2 : 2 * x * (y - x) = 2 * (x * (y - x)) := Nat.mul_assoc 2 x (y - x)
      omega
    have h2 : (x + (y - x)) * (x + (y - x)) =
        x * x + 2 * (x * (y - x)) + (y - x) * (y - x) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : (y - x) * x = x * (y - x) := Nat.mul_comm (y - x) x
      omega
    rw [hd, h1, h2]
    omega
  · have hle : y ≤ x := Nat.le_of_not_le h
    have hd : x = y + (x - y) := (Nat.add_sub_of_le hle).symm
    have h1 : 2 * (y + (x - y)) * y = 2 * (y * y) + 2 * (y * (x - y)) := by
      rw [Nat.mul_add, Nat.add_mul]
      have a1 : 2 * y * y = 2 * (y * y) := Nat.mul_assoc 2 y y
      have a2 : 2 * (x - y) * y = 2 * (y * (x - y)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (x - y) y]
      omega
    have h2 : (y + (x - y)) * (y + (x - y)) =
        y * y + 2 * (y * (x - y)) + (x - y) * (x - y) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have c1 : (x - y) * y = y * (x - y) := Nat.mul_comm (x - y) y
      omega
    rw [hd, h1, h2]
    omega
