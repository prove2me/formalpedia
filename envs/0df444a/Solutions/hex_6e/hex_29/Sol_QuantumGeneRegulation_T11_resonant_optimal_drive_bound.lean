-- Prove2me | solution 1 for QuantumGeneRegulation.T11_resonant_optimal_drive_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:03:06.284545+00:00
-- url     : https://prove2.me/submissions/4d74da05-6871-489c-a651-a644aaaefd58

import Mathlib.Tactic

theorem solution (y u : Int) :
    y * ((1 + u) * (1 + u)) ≤ (y + 1) * (y + u * u) := by
  nlinarith [mul_self_nonneg (y - u)]
