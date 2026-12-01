-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:17:01.83896+00:00
-- url     : https://prove2.me/submissions/b174d47c-af3f-4857-b57e-69d3e6d1f451

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s t : NNReal) : t ≤ s + t := by
  have h : t ≤ t + s := le_add_right (le_refl t)
  rwa [add_comm t s] at h
