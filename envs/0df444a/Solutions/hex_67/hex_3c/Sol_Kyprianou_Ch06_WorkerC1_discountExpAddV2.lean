-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountExpAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:48:00.15114+00:00
-- url     : https://prove2.me/submissions/daa53956-e4c9-416d-a3fe-a6b44dcabbb9

import Mathlib
set_option autoImplicit false
theorem solution
    (s t : Real) :
    Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
  have h : -(s + t) = (-s) + (-t) := by ring
  rw [h, Real.exp_add]
