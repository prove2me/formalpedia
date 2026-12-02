-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionSubsetUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:00:25.355783+00:00
-- url     : https://prove2.me/submissions/b71d58b5-8515-4e69-a32a-56d48e254e96

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T U V : Set α) (h1 : S ⊆ T) (h2 : U ⊆ V) : S ∪ U ⊆ T ∪ V := by
  exact Set.union_subset_union h1 h2
