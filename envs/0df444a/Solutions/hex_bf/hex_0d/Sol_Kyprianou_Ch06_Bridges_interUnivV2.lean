-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:37:58.95324+00:00
-- url     : https://prove2.me/submissions/18676d71-6d9c-49b5-872b-ee613ad04632

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ Set.univ = S := by
  simp
