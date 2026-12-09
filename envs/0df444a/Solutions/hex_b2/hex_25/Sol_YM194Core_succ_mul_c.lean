-- Prove2me | solution 1 for YM194Core.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:56:35.774793+00:00
-- url     : https://prove2.me/submissions/292243ba-38af-4f8a-b3fa-af5b06e2e4e5

import Theorems.hex_3d.hex_0e.Thm_YM194Core_add_assoc_c
import Theorems.hex_c4.hex_54.Thm_YM194Core_add_comm_c

open YM194Core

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
