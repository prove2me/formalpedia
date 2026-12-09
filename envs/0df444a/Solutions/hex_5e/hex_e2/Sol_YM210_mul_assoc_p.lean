-- Prove2me | solution 1 for YM210.mul_assoc_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:36:40.106399+00:00
-- url     : https://prove2.me/submissions/66d1ff01-9528-4f72-8a81-77216117dab8

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ
import Theorems.hex_8e.hex_80.Thm_YM210_mul_add_p

open YM210

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    Eq.trans (congrArg (· + a * b) (solution a b c))
      (mul_add_p a (b * c) b).symm
