-- Prove2me | solution 2 for YM191Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:31:54.890671+00:00
-- url     : https://prove2.me/submissions/532fabef-8aa7-4958-9906-03c495943c12

import Theorems.hex_57.hex_af.Thm_YM191Core_add_assoc_c

open YM191Core

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    calc a * (b + (c + 1))
      _ = a * (b + c) + a := rfl
      _ = (a * b + a * c) + a := congrArg (· + a) (solution a b c)
      _ = a * b + (a * c + a) := add_assoc_c (a * b) (a * c) a
