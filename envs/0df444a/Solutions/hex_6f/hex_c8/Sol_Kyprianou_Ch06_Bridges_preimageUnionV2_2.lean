-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:03.012322+00:00
-- url     : https://prove2.me/submissions/fd9df00f-d988-46ce-93a5-a9b40cb3e271

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
