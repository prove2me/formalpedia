-- Prove2me | solution 2 for SunflowerBehrendV2.planar_semiperimeter_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:21:04.828114+00:00
-- url     : https://prove2.me/submissions/53d62a5e-59d4-4127-8663-d4ee89dab60a

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (a b c : Nat)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
  have h1 : 0 < a + b + c := by omega
  have h2 : 0 < b + c - a := by omega
  have h3 : 0 < c + a - b := by omega
  have h4 : 0 < a + b - c := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
