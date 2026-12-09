-- Prove2me | solution 1 for YM193Core.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:50:26.818316+00:00
-- url     : https://prove2.me/submissions/7c31d753-5207-4606-b175-3f1967f01e28

import Theorems.hex_15.hex_8e.Thm_YM193Core_succ_mul_c
import Theorems.hex_1c.hex_40.Thm_YM193Core_zero_mul_c

open YM193Core

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_c a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_c b a).symm
