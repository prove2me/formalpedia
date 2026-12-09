-- Prove2me | solution 1 for YM193Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:50:43.50925+00:00
-- url     : https://prove2.me/submissions/a947c7e1-b248-4cc7-9ada-693f924b5ab4

import Theorems.hex_1e.hex_9a.Thm_YM193Core_add_assoc_c

open YM193Core

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    calc a * (b + (c + 1))
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := congrArg (· + a) (solution a b c)
      _ = a * b + (a * c + a) := add_assoc_c (a * b) (a * c) a
