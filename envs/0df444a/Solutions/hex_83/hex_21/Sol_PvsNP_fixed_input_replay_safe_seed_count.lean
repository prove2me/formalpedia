-- Prove2me | solution 1 for PvsNP.fixed_input_replay_safe_seed_count
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T20:34:33.999086+00:00
-- url     : https://prove2.me/submissions/c44efe59-7bc2-4a09-a40a-72c633441c5d

import Mathlib

set_option autoImplicit false

theorem solution {Seed Word : Type*} [DecidableEq Seed]
    (sourceSeeds badSeeds : Finset Seed) (falseInputs : Finset Word)
    (accepts : Word → Finset Seed)
    (witness : ∀ z ∈ badSeeds, ∃ x ∈ falseInputs, z ∈ accepts x) :
    sourceSeeds.card ≤ (sourceSeeds \ badSeeds).card +
      ∑ x ∈ falseInputs, (accepts x).card := by
  have cover : badSeeds ⊆ falseInputs.biUnion accepts := by
    intro z hz
    exact Finset.mem_biUnion.mpr (witness z hz)
  have split : sourceSeeds ⊆ (sourceSeeds \ badSeeds) ∪ badSeeds := by
    intro z hz
    by_cases h : z ∈ badSeeds
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
  calc
    _ ≤ ((sourceSeeds \ badSeeds) ∪ badSeeds).card := Finset.card_le_card split
    _ ≤ (sourceSeeds \ badSeeds).card + badSeeds.card := Finset.card_union_le _ _
    _ ≤ (sourceSeeds \ badSeeds).card + ∑ x ∈ falseInputs, (accepts x).card :=
      Nat.add_le_add_left ((Finset.card_le_card cover).trans Finset.card_biUnion_le) _

#print axioms solution
