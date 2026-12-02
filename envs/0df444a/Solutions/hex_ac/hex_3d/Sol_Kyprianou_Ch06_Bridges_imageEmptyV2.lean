-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.imageEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:24:15.711147+00:00
-- url     : https://prove2.me/submissions/3831eab1-a293-444d-9ac7-f4d95b1a0666

import Mathlib
set_option autoImplicit false
theorem solution (α β : Type) (f : α → β) :
    f '' (∅ : Set α) = ∅ := by
  simp
