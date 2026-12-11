-- Prove2me | solution 1 for SunflowerBehrendV2.mem_familyProduct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:55:41.993878+00:00
-- url     : https://prove2.me/submissions/4c7e9d63-78de-47d1-8e16-55680b2f82f4

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {U : Nat} {F G : List (List Nat)} {S : List Nat} :
    S ∈ familyProduct U F G ↔ ∃ A ∈ F, ∃ B ∈ G, S = A ++ shiftSet U B := by
  unfold familyProduct
  simp [List.mem_flatMap, List.mem_map, eq_comm]
