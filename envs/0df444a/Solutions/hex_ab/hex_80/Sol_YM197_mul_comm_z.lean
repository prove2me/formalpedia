-- Prove2me | solution 1 for YM197.mul_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:54:49.983485+00:00
-- url     : https://prove2.me/submissions/03f0cc4d-3194-44c8-8422-4b103beb25de

import Theorems.hex_9d.hex_a3.Thm_YM197_succ_mul_z
import Theorems.hex_58.hex_ac.Thm_YM197_zero_mul_z

open YM197

theorem solution : (a b : Nat) -> a * b = b * a
  | a, 0 => Eq.symm (zero_mul_z a)
  | a, Nat.succ b =>
      Eq.trans (congrArg (fun x => x + a) (solution a b)) (Eq.symm (succ_mul_z b a))
