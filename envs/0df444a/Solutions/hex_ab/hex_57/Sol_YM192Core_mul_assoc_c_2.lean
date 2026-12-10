-- Prove2me | solution 2 for YM192Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:41:41.39483+00:00
-- url     : https://prove2.me/submissions/2247a977-9bf8-4aa3-8516-3c5fe128eb3c

import Theorems.hex_f5.hex_e5.Thm_YM192Core_left_distrib_c

open YM192Core

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (solution a b c)
      _ = a * (b * c + b) := (left_distrib_c a (b * c) b).symm
