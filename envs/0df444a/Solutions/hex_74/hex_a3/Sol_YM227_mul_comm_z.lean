-- Prove2me | solution 1 for YM227.mul_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:21:19.643237+00:00
-- url     : https://prove2.me/submissions/844f6705-9466-405f-a7b8-e95076137211

import Definitions.hex_9f.hex_d9.Def_Core_851T1K
import Theorems.hex_01.hex_83.Thm_YM227_succ_mul_z
import Theorems.hex_01.hex_cf.Thm_YM227_zero_mul_z

open YM227

theorem solution (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (zero_mul_z a).symm
  | b + 1 => Eq.trans (congrArg (· + a) (solution a b)) (succ_mul_z b a).symm
