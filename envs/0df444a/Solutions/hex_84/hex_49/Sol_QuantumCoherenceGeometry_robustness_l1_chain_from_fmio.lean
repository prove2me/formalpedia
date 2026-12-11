-- Prove2me | solution 1 for QuantumCoherenceGeometry.robustness_l1_chain_from_fmio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:35.620176+00:00
-- url     : https://prove2.me/submissions/8f7fb6ac-c8fe-4f67-b278-561a107ae6f9

import Mathlib.Tactic
theorem solution (d c f r : Int)
    (hd : 3 ≤ d) (hr : 0 < r) (hchain : c ≤ 2 * (d - 1) * f) (hrob : 2 * f ≤ r) :
    c ≤ (d - 1) * r ∧
    r < (d - 1) * r ∧
    (d - 1) * r - r = (d - 2) * r := by
  refine ⟨?_, by nlinarith, by ring⟩
  nlinarith [mul_le_mul_of_nonneg_left hrob (by linarith : (0:Int) ≤ d - 1)]
