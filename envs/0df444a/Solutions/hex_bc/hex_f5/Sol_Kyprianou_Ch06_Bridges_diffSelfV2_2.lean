-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.diffSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:09.856692+00:00
-- url     : https://prove2.me/submissions/44a057d9-a84a-4444-baa2-649c0b58c256

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S \ S = (∅ : Set α) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
