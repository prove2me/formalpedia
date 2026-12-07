-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.interEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:10.435755+00:00
-- url     : https://prove2.me/submissions/20a2b38f-562e-4e98-877b-c6de938e0f01

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ (∅ : Set α) = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
