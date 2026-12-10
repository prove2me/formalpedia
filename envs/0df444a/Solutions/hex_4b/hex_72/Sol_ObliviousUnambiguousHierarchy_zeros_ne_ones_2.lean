-- Prove2me | solution 2 for ObliviousUnambiguousHierarchy.zeros_ne_ones
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T10:44:38.185481+00:00
-- url     : https://prove2.me/submissions/c8e6ac07-db64-4342-a841-24369c28cec2

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution {n : Nat} (hn : 1 ≤ n) : zeros n ≠ ones n := by
  intro h
  unfold zeros ones at h
  have := congrArg (fun l => l.head?) h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp [List.replicate_succ] at this
