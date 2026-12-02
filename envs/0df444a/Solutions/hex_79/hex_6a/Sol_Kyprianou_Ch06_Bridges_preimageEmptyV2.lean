-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:22:32.691537+00:00
-- url     : https://prove2.me/submissions/0485788b-05e4-4946-870b-f5c3dd67b6d6

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) :
    f ⁻¹' (∅ : Set β) = ∅ := by
  rfl
