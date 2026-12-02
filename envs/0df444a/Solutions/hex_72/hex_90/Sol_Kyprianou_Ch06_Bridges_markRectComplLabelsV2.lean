-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectComplLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:11:19.382851+00:00
-- url     : https://prove2.me/submissions/500e3d59-c1f4-4a69-ba88-57a85c59330d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∉ L ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.2 ∈ m} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hnmem, hm⟩
    refine ⟨hm, ?_⟩
    intro hcon
    exact hnmem hcon.1
  · rintro ⟨hm, hcon⟩
    refine ⟨?_, hm⟩
    intro hmem
    exact hcon ⟨hmem, hm⟩
