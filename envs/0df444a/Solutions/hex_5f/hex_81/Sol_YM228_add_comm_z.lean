-- Prove2me | solution 1 for YM228.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:18:37.29724+00:00
-- url     : https://prove2.me/submissions/962be5a1-3c53-471e-a3a8-e28c1d70d2c1

import Theorems.hex_0d.hex_eb.Thm_YM228_succ_add_z
import Theorems.hex_13.hex_dc.Thm_YM228_zero_add_z

open YM228

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zero_add_z a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (solution a b)) (succ_add_z b a).symm
