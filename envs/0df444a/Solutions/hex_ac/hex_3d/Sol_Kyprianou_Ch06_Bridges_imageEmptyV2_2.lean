-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.imageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:34.476566+00:00
-- url     : https://prove2.me/submissions/898e3957-d9af-46eb-9620-2ad9b1d58588

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) :
    f '' (∅ : Set α) = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
