-- Prove2me | solution 1 for QuantumCRNT.T35_HJS_initial_uphill_curvature_positive
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:45.994826+00:00
-- url     : https://prove2.me/submissions/56a298af-abbd-4058-a0f6-cae93c94a53a

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (Om r0 : Int) (hOm : Om ≠ 0) (hr0 : r0 ≠ 0) :
    0 < 4 * (Om * Om) * (r0 * r0) := by
  have h1 : 0 < Om * Om := mul_self_pos.mpr hOm
  have h2 : 0 < r0 * r0 := mul_self_pos.mpr hr0
  have := mul_pos h1 h2
  nlinarith
