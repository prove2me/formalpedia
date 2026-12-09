-- Prove2me | solution 1 for YM210.mul_add_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:35:17.107136+00:00
-- url     : https://prove2.me/submissions/9e60a133-16e9-4741-950f-a92e989ef02e

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_a3.hex_35.Thm_YM210_add_assoc_p

open YM210

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (· + a) (solution a b c))
      (add_assoc_p (a * b) (a * c) a)
