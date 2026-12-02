-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.interSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:48:56.720105+00:00
-- url     : https://prove2.me/submissions/097c0e20-04bc-4a83-acb8-0cac769dd463

import Mathlib
set_option autoImplicit false
theorem solution (α : Type) (S : Set α) : S ∩ S = S := by
  simp
