-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.subsetUnionLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:28:31.72221+00:00
-- url     : https://prove2.me/submissions/25501caa-750e-426f-a095-0f72e2bab31a

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S T : Set α) : S ⊆ S ∪ T := by 
  first | rfl | trivial | tauto
