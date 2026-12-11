-- Prove2me | solution 2 for SunflowerBehrendV2.mem_setInter
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:53:49.603153+00:00
-- url     : https://prove2.me/submissions/20a8d00a-7765-46c7-802e-307be805acb9

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {x : Nat} {A B : List Nat} :
    x ∈ setInter A B ↔ x ∈ A ∧ x ∈ B := by
  unfold setInter
  simp [List.mem_filter]
