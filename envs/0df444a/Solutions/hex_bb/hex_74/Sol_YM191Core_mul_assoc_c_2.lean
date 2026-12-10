-- Prove2me | solution 2 for YM191Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:32:28.360913+00:00
-- url     : https://prove2.me/submissions/10daf352-8599-40f5-8bca-c2de494525e2

import Theorems.hex_b9.hex_9d.Thm_YM191Core_left_distrib_c

open YM191Core

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    calc (a * b) * (c + 1)
      _ = (a * b) * c + a * b := rfl
      _ = a * (b * c) + a * b := congrArg (· + a * b) (solution a b c)
      _ = a * (b * c + b) := (left_distrib_c a (b * c) b).symm
