-- Prove2me | solution 1 for QuantumCoherenceGeometry.smio_probabilistic_ceiling_strictly_below_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:32.513418+00:00
-- url     : https://prove2.me/submissions/68411a6c-9e65-4d5b-abb2-4f20bb5b6b8b

import Mathlib.Tactic
theorem solution (rp rt Z : Int)
    (hZ : 0 < Z) (hrp : 0 < rp) (hlt : rp < rt) :
    (Z + rp) * rt - rp * (Z + rt) = Z * (rt - rp) ∧
    rp * (Z + rt) < (Z + rp) * rt ∧
    0 < rp * (Z + rt) := by
  refine ⟨by ring, ?_, by nlinarith⟩
  nlinarith [mul_pos hZ (sub_pos.2 hlt)]
