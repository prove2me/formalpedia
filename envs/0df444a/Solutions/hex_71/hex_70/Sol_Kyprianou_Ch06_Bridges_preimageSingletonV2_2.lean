-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.preimageSingletonV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:36.964481+00:00
-- url     : https://prove2.me/submissions/25030ca2-de30-40d3-8d4f-ae4fce93f509

import Mathlib
set_option autoImplicit false
theorem solution
    (α β : Type) (f : α → β) (b : β) :
    f ⁻¹' {b} = {a | f a = b} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
