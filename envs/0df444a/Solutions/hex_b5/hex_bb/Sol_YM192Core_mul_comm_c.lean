-- Prove2me | solution 1 for YM192Core.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:40:50.461694+00:00
-- url     : https://prove2.me/submissions/19ce095a-d9dc-4e22-ac3a-db68529da0a1

import Theorems.hex_23.hex_58.Thm_YM192Core_succ_mul_c
import Theorems.hex_15.hex_01.Thm_YM192Core_zero_mul_c

open YM192Core

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_c a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_c b a).symm
