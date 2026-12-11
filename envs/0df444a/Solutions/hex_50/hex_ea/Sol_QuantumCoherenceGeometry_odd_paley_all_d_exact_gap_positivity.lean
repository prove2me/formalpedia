-- Prove2me | solution 1 for QuantumCoherenceGeometry.odd_paley_all_d_exact_gap_positivity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:33.506758+00:00
-- url     : https://prove2.me/submissions/80df23d3-bf12-4250-a859-f55681da6fa6

import Mathlib.Tactic
theorem solution (d : Int) (hd : 3 ≤ d) :
    (d - 1) * (d - 1) - d = d * (d - 3) + 1 ∧
    d < (d - 1) * (d - 1) ∧
    d * d < (d - 1) * (d - 1) * d := by
  refine ⟨by ring, by nlinarith, by nlinarith [mul_pos (by linarith : (0:Int) < d) (by linarith : (0:Int) < d)]⟩
