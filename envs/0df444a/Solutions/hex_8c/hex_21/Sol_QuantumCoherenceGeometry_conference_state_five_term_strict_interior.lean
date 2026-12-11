-- Prove2me | solution 1 for QuantumCoherenceGeometry.conference_state_five_term_strict_interior
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:36.460458+00:00
-- url     : https://prove2.me/submissions/7167c003-0cf2-423f-aaea-4576a7088835

import Mathlib.Tactic
theorem solution (d : Int) (hd : 3 ≤ d) :
    4 * (d - 1) * (d - 1) - 4 * (d - 1) = 4 * ((d - 1) * (d - 2)) ∧
    4 * (d - 1) < 4 * (d - 1) * (d - 1) ∧
    4 < 4 * (d - 1) := by
  refine ⟨by ring, by nlinarith, by linarith⟩
