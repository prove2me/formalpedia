-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.preimageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:30:57.243021+00:00
-- url     : https://prove2.me/submissions/af8b7ddf-a32e-4dd1-83ea-9f9ddd437b22

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) (b : β) :
    f ⁻¹' {b} = {a | f a = b} := by
  rfl
