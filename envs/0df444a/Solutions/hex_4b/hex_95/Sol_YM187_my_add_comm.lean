-- Prove2me | solution 1 for YM187.my_add_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:30:02.74299+00:00
-- url     : https://prove2.me/submissions/1c92da29-6e71-427b-8a3b-236ea4d2ebfd

import Theorems.hex_80.hex_58.Thm_YM187_my_succ_add
import Theorems.hex_67.hex_c4.Thm_YM187_my_zero_add

open YM187

theorem solution : ∀ a b : Nat, a + b = b + a
  | a, 0 => Eq.symm (my_zero_add a)
  | a, b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (Eq.symm (my_succ_add b a))
