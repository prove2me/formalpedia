-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDiffMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:07:27.910914+00:00
-- url     : https://prove2.me/submissions/7fc76759-6ad9-40d9-ab59-69d7194e41af

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 \ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hL, h1, h2⟩
    exact ⟨⟨hL, h1⟩, fun hcon => h2 hcon.2⟩
  · rintro ⟨⟨hL, h1⟩, hcon⟩
    refine ⟨hL, h1, ?_⟩
    intro h2
    exact hcon ⟨hL, h2⟩
