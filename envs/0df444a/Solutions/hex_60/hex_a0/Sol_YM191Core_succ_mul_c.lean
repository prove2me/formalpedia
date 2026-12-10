-- Prove2me | solution 1 for YM191Core.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:31:21.478049+00:00
-- url     : https://prove2.me/submissions/bcd40fe1-707c-4837-8419-04ed7153ca4f

import Theorems.hex_57.hex_af.Thm_YM191Core_add_assoc_c
import Theorems.hex_6a.hex_80.Thm_YM191Core_add_comm_c

open YM191Core

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 =>
    calc (a + 1) * (b + 1)
      _ = (a + 1) * b + (a + 1) := rfl
      _ = (a * b + b) + (a + 1) := congrArg (· + (a + 1)) (solution a b)
      _ = ((a * b + b) + a) + 1 := (add_assoc_c (a * b + b) a 1).symm
      _ = (a * b + (b + a)) + 1 := congrArg (· + 1) (add_assoc_c (a * b) b a)
      _ = (a * b + (a + b)) + 1 := congrArg (fun x => (a * b + x) + 1) (add_comm_c b a)
      _ = ((a * b + a) + b) + 1 := congrArg (· + 1) (add_assoc_c (a * b) a b).symm
      _ = (a * b + a) + (b + 1) := add_assoc_c (a * b + a) b 1
