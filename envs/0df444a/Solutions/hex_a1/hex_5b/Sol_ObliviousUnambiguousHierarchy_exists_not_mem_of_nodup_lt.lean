-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.exists_not_mem_of_nodup_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T17:37:36.844862+00:00
-- url     : https://prove2.me/submissions/5a16a06e-f934-4d0b-98e4-795bdd8ec5cc

import Mathlib
import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution {α : Type} [DecidableEq α] :
    ∀ (U Q : List α), U.Nodup → Q.length < U.length → ∃ s ∈ U, s ∉ Q := by
  intro U Q hU hlt
  by_contra h
  push_neg at h
  have : U.toFinset ⊆ Q.toFinset := by
    intro x hx; simpa using h x (by simpa using hx)
  have h1 := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup hU] at h1
  have := List.toFinset_card_le Q
  omega
