-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.discountExpMulAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:45:47.316841+00:00
-- url     : https://prove2.me/submissions/b0a0ae87-a9ab-4a54-b94c-b980d3781a41

import Mathlib
set_option autoImplicit false
theorem solution
    (s t : Real) :
    Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t) := by
  have h : -(s + t) = (-s) + (-t) := by ring
  rw [h, Real.exp_add]
