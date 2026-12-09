-- Prove2me | solution 1 for CartesianWedgeSNF.thm1_odd_cycle_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:21:37.892684+00:00
-- url     : https://prove2.me/submissions/679d5287-4a58-4dd5-9200-4fa88dd0d4af

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution (h : Nat) :
    4 * (h * (h + 1)) + 1 = (2 * h + 1) * (2 * h + 1) := by
  calc
    4 * (h * (h + 1)) + 1
        = 4 * (h * h + h) + 1 := by rw [Nat.mul_add, Nat.mul_one]
    _ = 4 * (h * h) + 4 * h + 1 := by rw [Nat.mul_add]
    _ = (2 * h + 1) * (2 * h + 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have h4 : 2 * h * (2 * h) = 4 * (h * h) := by
            calc 2 * h * (2 * h) = 2 * (2 * (h * h)) := by
                  rw [Nat.mul_assoc 2 h (2 * h), Nat.mul_comm h (2 * h), Nat.mul_assoc 2 h h]
              _ = 4 * (h * h) := by rw [← Nat.mul_assoc]
          rw [h4]
          omega
