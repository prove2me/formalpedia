-- Prove2me | solution 1 for SunflowerBehrendV2.planar_semiperimeter_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:01:56.457724+00:00
-- url     : https://prove2.me/submissions/37b68569-3bf2-4d8d-8dec-2f95b7f48f10

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (a b c : Nat)
    (hab : c < a + b) (hbc : a < b + c) (hca : b < c + a) :
    0 < (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c) := by
  have h1 : 0 < a + b + c := by omega
  have h2 : 0 < b + c - a := by omega
  have h3 : 0 < c + a - b := by omega
  have h4 : 0 < a + b - c := by omega
  positivity
