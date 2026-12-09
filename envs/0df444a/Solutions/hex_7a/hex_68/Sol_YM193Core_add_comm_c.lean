-- Prove2me | solution 1 for YM193Core.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:49:41.780939+00:00
-- url     : https://prove2.me/submissions/0e50e263-b9e9-4883-a9f4-368e0aa9e23f

import Theorems.hex_34.hex_97.Thm_YM193Core_succ_add_c
import Theorems.hex_1b.hex_9d.Thm_YM193Core_zero_add_c

open YM193Core

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_c a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_c b a).symm
