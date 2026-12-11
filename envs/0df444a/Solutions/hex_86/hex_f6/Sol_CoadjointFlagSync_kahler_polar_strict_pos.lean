-- Prove2me | solution 1 for CoadjointFlagSync.kahler_polar_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:48:06.375091+00:00
-- url     : https://prove2.me/submissions/f1844e19-cb91-4308-83cb-94aa3678eed7

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int)
    (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2)
    (hpos : 0 < ap1 * am2) :
    0 < 4 * (ap1 * am2 + am1 * ap2) := by
  have hp2 : 0 ≤ am1 * ap2 := Int.mul_nonneg h2 h3
  omega
