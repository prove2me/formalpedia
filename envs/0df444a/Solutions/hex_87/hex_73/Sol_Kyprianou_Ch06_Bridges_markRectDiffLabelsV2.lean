-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDiffLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:07:16.516504+00:00
-- url     : https://prove2.me/submissions/0587ee95-48e0-40be-a43a-38d55c3e7d02

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hm⟩
    exact ⟨⟨h1, hm⟩, fun hcon => h2 hcon.1⟩
  · rintro ⟨⟨h1, hm⟩, hcon⟩
    refine ⟨⟨h1, ?_⟩, hm⟩
    intro h2
    exact hcon ⟨h2, hm⟩
