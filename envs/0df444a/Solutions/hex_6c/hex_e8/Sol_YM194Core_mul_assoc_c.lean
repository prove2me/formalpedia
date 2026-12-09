-- Prove2me | solution 1 for YM194Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:57:42.00059+00:00
-- url     : https://prove2.me/submissions/31ba39a7-2dd6-4f77-84eb-05cf8a941f64

import Theorems.hex_f5.hex_2d.Thm_YM194Core_left_distrib_c

open YM194Core

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (solution a b c)
      _ = a * (b * c + b) := (left_distrib_c a (b * c) b).symm
