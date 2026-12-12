-- Prove2me | solution 1 for EdgeReconV2.mem_allPairs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:25:16.299311+00:00
-- url     : https://prove2.me/submissions/43b1e1ae-2639-43b7-b2c5-fe373472751d

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution {n : Nat} (e : Fin n × Fin n) :
    e ∈ allPairs n ↔ e.1.val < e.2.val := by
  unfold allPairs
  simp only [List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, h⟩
    by_cases hlt : u.val < v.val
    · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
      subst h; exact hlt
    · simp [hlt] at h
  · intro hlt
    refine ⟨e.1, e.2, ?_⟩
    simp [hlt]
