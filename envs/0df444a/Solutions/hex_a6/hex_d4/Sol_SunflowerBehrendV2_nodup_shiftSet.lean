-- Prove2me | solution 1 for SunflowerBehrendV2.nodup_shiftSet
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:54:17.67406+00:00
-- url     : https://prove2.me/submissions/407959b0-58d9-442f-a92d-45f2cb4e6840

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution (offset : Nat) {B : List Nat} (h : NoDup B) : NoDup (shiftSet offset B) := by
  induction B with
  | nil => trivial
  | cons a rest ih =>
      simp only [shiftSet, List.map_cons, NoDup]
      refine ⟨?_, ih h.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
      have : y = a := by omega
      subst this
      exact h.1 hy
