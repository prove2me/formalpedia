-- Prove2me | solution 1 for YM193Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:51:16.831778+00:00
-- url     : https://prove2.me/submissions/e101db88-4dcd-4a78-b7cf-200b16dfc579

import Theorems.hex_4e.hex_f6.Thm_YM193Core_left_distrib_c

open YM193Core

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (solution a b c)
      _ = a * (b * c + b) := (left_distrib_c a (b * c) b).symm
