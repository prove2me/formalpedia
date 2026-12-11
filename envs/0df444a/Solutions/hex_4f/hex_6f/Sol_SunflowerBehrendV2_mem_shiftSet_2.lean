-- Prove2me | solution 2 for SunflowerBehrendV2.mem_shiftSet
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:54:06.366751+00:00
-- url     : https://prove2.me/submissions/39de7deb-0ce0-46c6-aecd-1c88afdeec49

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {offset x : Nat} {B : List Nat} :
    x ∈ shiftSet offset B ↔ ∃ y ∈ B, y + offset = x := by
  unfold shiftSet
  exact List.mem_map
