-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interDiffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:45:53.233375+00:00
-- url     : https://prove2.me/submissions/26c88512-2990-4687-85f6-bd08da2f2824

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (s t u : Set α) :
    (s ∩ t) \ u = (s \ u) ∩ (t \ u) := by
  ext x
  simp
  tauto
