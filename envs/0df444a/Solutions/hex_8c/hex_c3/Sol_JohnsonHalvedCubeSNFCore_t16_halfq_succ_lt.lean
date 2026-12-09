-- Prove2me | solution 1 for JohnsonHalvedCubeSNFCore.t16_halfq_succ_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:30:10.542476+00:00
-- url     : https://prove2.me/submissions/c2b83805-b15d-48f7-b743-cfd3872e0f32

import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore

theorem solution : ∀ m : Nat, m >= 3 → m + 2 < 2 ^ m
  | 0, h => absurd h (by decide)
  | 1, h => absurd h (by decide)
  | 2, h => absurd h (by decide)
  | 3, _ => by decide
  | k + 4, _ =>
    have hih : (k + 3) + 2 < 2 ^ (k + 3) := solution (k + 3) (Nat.le_add_left 3 k)
    have h1 : 1 <= 2 ^ (k + 3) := Nat.succ_le_of_lt (@Nat.pow_pos 2 (k + 3) (by decide))
    have h2 : (k + 4) + 2 < 2 ^ (k + 3) + 1 := Nat.succ_lt_succ hih
    have h3 : 2 ^ (k + 3) + 1 <= 2 ^ (k + 3) + 2 ^ (k + 3) := Nat.add_le_add_left h1 (2 ^ (k + 3))
    have h4 : 2 ^ (k + 3) + 2 ^ (k + 3) = 2 ^ (k + 4) := by
      rw [Nat.pow_succ 2 (k + 3), Nat.mul_two]
    Nat.lt_of_lt_of_le h2 (h4 ▸ h3)
