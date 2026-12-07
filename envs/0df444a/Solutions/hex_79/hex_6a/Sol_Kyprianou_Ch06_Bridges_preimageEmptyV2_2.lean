-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:38.593481+00:00
-- url     : https://prove2.me/submissions/3c1ba2fb-5b49-4ccd-a8fb-3a9c6129d90f

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) :
    f ⁻¹' (∅ : Set β) = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
