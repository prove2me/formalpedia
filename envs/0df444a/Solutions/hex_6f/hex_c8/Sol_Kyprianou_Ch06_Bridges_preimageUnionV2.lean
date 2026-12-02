-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:21:54.024191+00:00
-- url     : https://prove2.me/submissions/f76bab11-9e9e-4885-bab5-c398a9868911

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (s t : Set β) :
    f ⁻¹' (s ∪ t) = f ⁻¹' s ∪ f ⁻¹' t := by
  rfl
