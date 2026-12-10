-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.zeros_ne_ones
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:38:03.179285+00:00
-- url     : https://prove2.me/submissions/885ba66d-d066-414e-9163-732c1e6442da

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy
theorem solution {n : Nat} (hn : 1 ≤ n) : zeros n ≠ ones n := by
  intro h
  have h2 := congrArg (fun l => l[0]?) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [zeros, ones, List.replicate_succ] at h2
