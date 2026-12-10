-- Prove2me | solution 1 for YM188.my_add_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:39:58.630352+00:00
-- url     : https://prove2.me/submissions/84f38af8-6c29-4f95-993c-89f2a8966d0a

import Theorems.hex_93.hex_be.Thm_YM188_my_succ_add
import Theorems.hex_52.hex_6b.Thm_YM188_my_zero_add

open YM188

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => Eq.symm (my_zero_add a)
  | Nat.succ n => Eq.trans (congrArg Nat.succ (solution a n)) (Eq.symm (my_succ_add n a))
