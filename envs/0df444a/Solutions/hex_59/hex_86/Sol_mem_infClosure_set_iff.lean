-- Prove2me | solution 1 for mem_infClosure_set_iff
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T14:23:37.061758+00:00
-- url     : https://prove2.me/submissions/53ef4ce4-05df-436c-8a85-cf3239077a7f

import Mathlib

-- Backported source declarations from Mathlib at 6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b.
-- Mathlib is distributed under Apache-2.0; original source retained separately.
section CompactSystemBackport
open Set
namespace IsCompactSystem
variable {α : Type*} {S : Set (Set α)}

variable {ι : Type*} {α : ι → Type*}

end IsCompactSystem
end CompactSystemBackport

variable {𝓧 𝓨 𝓚 𝓚' ι : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)} {s t : Set 𝓧} {f : ℕ → Set 𝓧}




variable {α : Type*} {S : Set (Set α)}

set_option autoImplicit false

theorem solution (s : Set α) :
    s ∈ infClosure S ↔ ∃ L : Finset (Set α), L.Nonempty ∧ s = ⋂₀ L ∧ ↑L ⊆ S := by
  have bridge : ∀ (t : Finset (Set α)) (ht : t.Nonempty), t.inf' ht id = ⋂₀ (↑t : Set (Set α)) := by
    intro t ht
    apply Set.Subset.antisymm
    · apply Set.subset_sInter
      intro b hb
      exact Finset.inf'_le id hb
    · apply Finset.le_inf' ht id
      intro b hb
      exact Set.sInter_subset_of_mem hb
  simp only [infClosure, ClosureOperator.ofPred_apply, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht, hsub, heq⟩
    exact ⟨t, ht, heq.symm.trans (bridge t ht), hsub⟩
  · rintro ⟨L, hLne, hseq, hLS⟩
    exact ⟨L, hLne, hLS, (bridge L hLne).trans hseq.symm⟩

