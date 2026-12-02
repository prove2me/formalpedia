-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectComplBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:45:14.875554+00:00
-- url     : https://prove2.me/submissions/a7fafb6e-b887-4203-9485-631ebffd7176

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (L : Set NNReal) (m : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m}ᶜ = {a : NNReal × ExcursionMarkV2 | a.1 ∈ Lᶜ ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ mᶜ}) := by
  ext a
  simp only [mem_compl_iff, mem_ofPred_eq, mem_union]
  constructor
  · intro h
    by_cases hL : a.1 ∈ L
    · right
      exact ⟨mem_univ a.1, fun hm => h ⟨hL, hm⟩⟩
    · left
      exact ⟨hL, mem_univ a.2⟩
  · rintro (⟨hL, _⟩ | ⟨_, hM⟩)
    · intro hcon
      exact hL hcon.1
    · intro hcon
      exact hM hcon.2
