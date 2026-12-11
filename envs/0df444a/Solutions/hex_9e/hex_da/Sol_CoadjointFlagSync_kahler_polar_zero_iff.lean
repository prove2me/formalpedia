-- Prove2me | solution 1 for CoadjointFlagSync.kahler_polar_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:48:23.053493+00:00
-- url     : https://prove2.me/submissions/e607c935-2ff9-4988-a38a-0e5a1a8e1ece

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution (ap1 am1 ap2 am2 : Int)
    (h1 : 0 ≤ ap1) (h2 : 0 ≤ am1) (h3 : 0 ≤ ap2) (h4 : 0 ≤ am2) :
    4 * (ap1 * am2 + am1 * ap2) = 0 ↔ ap1 * am2 = 0 ∧ am1 * ap2 = 0 := by
  have hp1 : 0 ≤ ap1 * am2 := Int.mul_nonneg h1 h4
  have hp2 : 0 ≤ am1 * ap2 := Int.mul_nonneg h2 h3
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨ha, hb⟩
    omega
