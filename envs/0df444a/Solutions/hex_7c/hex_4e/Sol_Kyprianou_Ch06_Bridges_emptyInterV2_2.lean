-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.emptyInterV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:09.802354+00:00
-- url     : https://prove2.me/submissions/eb615edb-38e1-473a-9986-67ab93b06bb7

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : (∅ : Set α) ∩ S = ∅ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
