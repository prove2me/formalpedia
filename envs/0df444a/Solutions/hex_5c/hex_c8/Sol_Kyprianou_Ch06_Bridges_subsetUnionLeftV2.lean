-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.subsetUnionLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:44:37.193405+00:00
-- url     : https://prove2.me/submissions/596c43ac-522e-46ea-9e4c-0697139816c7

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ⊆ S ∪ T := by
  exact Set.subset_union_left
