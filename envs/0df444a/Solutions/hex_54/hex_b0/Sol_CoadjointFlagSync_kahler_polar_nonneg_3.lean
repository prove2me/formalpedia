-- Prove2me | solution 3 for CoadjointFlagSync.kahler_polar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:47:54.956474+00:00
-- url     : https://prove2.me/submissions/04edf5d2-a878-41b8-8da7-6d41ce53489c

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int)
    (h1 : 0 ≤ ap1) (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2) (h4 : 0 ≤ am2) :
    0 ≤ 4 * (ap1 * am2 + am1 * ap2) := by
  have hp1 : 0 ≤ ap1 * am2 := Int.mul_nonneg h1 h4
  have hp2 : 0 ≤ am1 * ap2 := Int.mul_nonneg h2 h3
  omega
