-- Prove2me | solution 1 for WelshChromaticSharp.k3_nat_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:06:58.563825+00:00
-- url     : https://prove2.me/submissions/979ea3b4-531d-4903-a8f8-695495a3ca24

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution (x y : Nat) : (x + y) ^ 2 = x * x + 2 * (x * y) + y * y := by
  rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hcomm : y * x = x * y := Nat.mul_comm y x
  rw [hcomm]; omega
