-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.emptyInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:40:12.806315+00:00
-- url     : https://prove2.me/submissions/8d6c3796-650e-465d-88c9-de0dad78bcda

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : (∅ : Set α) ∩ S = ∅ := by
  simp
