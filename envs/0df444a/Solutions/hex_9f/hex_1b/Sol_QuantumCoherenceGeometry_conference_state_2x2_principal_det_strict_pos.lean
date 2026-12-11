-- Prove2me | solution 1 for QuantumCoherenceGeometry.conference_state_2x2_principal_det_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:34.432301+00:00
-- url     : https://prove2.me/submissions/63e544a2-7d70-4e42-95e8-4f9741245481

import Mathlib.Tactic
theorem solution (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (1 * 1) - 1 = d - 2 ∧
    0 < (d - 1) * (1 * 1) - 1 ∧
    0 < d * (1 * 1) - 1 ∧
    (d - 1) * (d - 1) - 1 = d * (d - 2) ∧
    0 < (d - 1) * (d - 1) - 1 := by
  refine ⟨by ring, by nlinarith, by nlinarith, by ring, by nlinarith⟩
