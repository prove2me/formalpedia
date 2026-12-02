-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetUnionRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:46:47.609296+00:00
-- url     : https://prove2.me/submissions/bbc7a0ff-809f-45ca-994c-37ba246fa5f9

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : T ⊆ S ∪ T := by
  exact Set.subset_union_right
