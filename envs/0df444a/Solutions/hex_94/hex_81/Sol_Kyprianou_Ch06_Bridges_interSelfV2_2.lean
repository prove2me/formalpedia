-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.interSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:38.337481+00:00
-- url     : https://prove2.me/submissions/82736bd5-684b-4e9c-9473-b47036415526

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ S = S := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
