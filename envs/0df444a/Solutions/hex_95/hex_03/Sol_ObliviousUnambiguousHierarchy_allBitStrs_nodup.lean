-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.allBitStrs_nodup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:42:38.044831+00:00
-- url     : https://prove2.me/submissions/d9216a1d-1dc3-4075-a683-bf6e48650957

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_48.hex_8d.Thm_ObliviousUnambiguousHierarchy_nodup_map_cons

open ObliviousUnambiguousHierarchy

theorem solution : ∀ (n : Nat), (allBitStrs n).Nodup
  | 0 => by simp [allBitStrs]
  | n + 1 => by
      have ih := solution n
      simp only [allBitStrs, List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_cons _ ih
      · exact nodup_map_cons _ ih
      · intro x hx y hy heq
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨a, _, rfl⟩
        rcases hy with ⟨b, _, rfl⟩
        cases heq
