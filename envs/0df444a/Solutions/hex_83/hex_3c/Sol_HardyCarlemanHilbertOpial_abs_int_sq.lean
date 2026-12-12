-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.abs_int_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:40:08.245416+00:00
-- url     : https://prove2.me/submissions/17f87026-c94a-4dde-9181-e3dfe27553b1

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (x : Int) : ((x.natAbs : Int)) ^ 2 = x ^ 2 := by
  rcases Int.natAbs_eq x with h | h <;> rw [h] <;> simp [Int.pow_succ, Int.neg_mul_neg]
