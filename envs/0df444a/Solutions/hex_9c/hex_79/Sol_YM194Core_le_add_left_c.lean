-- Prove2me | solution 1 for YM194Core.le_add_left_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:58:49.347414+00:00
-- url     : https://prove2.me/submissions/1cd086c2-f75a-488d-99a7-4dd301549c75

import Theorems.hex_99.hex_79.Thm_YM194Core_succ_add_c
import Theorems.hex_82.hex_96.Thm_YM194Core_zero_add_c

open YM194Core

theorem solution (b : Nat) : ∀ a : Nat, b ≤ a + b
  | 0 => Eq.mp (congrArg (b ≤ ·) (zero_add_c b).symm) (Nat.le_refl b)
  | a + 1 =>
    have h1 : b ≤ a + b := solution b a
    have h2 : b ≤ (a + b) + 1 := Nat.le.step h1
    Eq.mp (congrArg (b ≤ ·) (succ_add_c a b).symm) h2
