-- Prove2me | solution 1 for YM191Core.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:30:52.618944+00:00
-- url     : https://prove2.me/submissions/6de769c9-b525-4e89-af9e-ea426a6b60a7

import Theorems.hex_13.hex_8b.Thm_YM191Core_succ_add_c
import Theorems.hex_d0.hex_3e.Thm_YM191Core_zero_add_c

open YM191Core

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_c a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_c b a).symm
