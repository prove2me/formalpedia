-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:38:07.300404+00:00
-- url     : https://prove2.me/submissions/98050b04-2761-4e1b-b2bf-4f0e4db46ee3

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ (∅ : Set α) = ∅ := by
  simp
