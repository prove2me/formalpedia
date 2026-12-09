-- Prove2me | solution 1 for YM197.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:54:00.108811+00:00
-- url     : https://prove2.me/submissions/e6ada4e7-a068-4342-a083-b67df85fb261

import Theorems.hex_4d.hex_95.Thm_YM197_succ_add_z
import Theorems.hex_28.hex_98.Thm_YM197_zero_add_z

open YM197

theorem solution : (a b : Nat) -> a + b = b + a
  | a, 0 => Eq.symm (zero_add_z a)
  | a, Nat.succ b =>
      Eq.trans (congrArg Nat.succ (solution a b)) (Eq.symm (succ_add_z b a))
