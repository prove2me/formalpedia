-- Prove2me | solution 2 for YM192Core.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:40:05.007102+00:00
-- url     : https://prove2.me/submissions/2863e4f7-5e79-4dcb-9509-f4b104821198

import Theorems.hex_da.hex_03.Thm_YM192Core_succ_add_c
import Theorems.hex_f8.hex_f1.Thm_YM192Core_zero_add_c

open YM192Core

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_c a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_c b a).symm
