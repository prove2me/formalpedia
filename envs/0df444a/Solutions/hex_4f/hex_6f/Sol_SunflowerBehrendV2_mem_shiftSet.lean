-- Prove2me | solution 1 for SunflowerBehrendV2.mem_shiftSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:54:02.372363+00:00
-- url     : https://prove2.me/submissions/0b8e6477-dfe2-404d-a287-ad001d3746b4

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Basic
import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {offset x : Nat} {B : List Nat} :
    x ∈ shiftSet offset B ↔ ∃ y ∈ B, y + offset = x := by
  simp [shiftSet]
