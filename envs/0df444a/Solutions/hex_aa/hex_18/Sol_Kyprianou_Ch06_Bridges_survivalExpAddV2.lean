-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalExpAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:52:54.257+00:00
-- url     : https://prove2.me/submissions/87d6428f-743c-4c4c-aa4b-721270676c23

import Mathlib
set_option autoImplicit false

theorem solution
    (q s t : Real) : Real.exp (-q * (s + t)) = Real.exp (-q * s) * Real.exp (-q * t) := by
  have h : -q * (s + t) = (-q * s) + (-q * t) := by ring
  rw [h, Real.exp_add]
