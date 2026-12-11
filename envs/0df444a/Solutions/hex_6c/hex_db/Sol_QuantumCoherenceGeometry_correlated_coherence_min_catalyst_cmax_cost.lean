-- Prove2me | solution 1 for QuantumCoherenceGeometry.correlated_coherence_min_catalyst_cmax_cost
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:25:30.693121+00:00
-- url     : https://prove2.me/submissions/50ff9ef0-f6fb-4199-9331-0fcbe038e785

import Mathlib.Tactic
theorem solution (rp rt rc Z : Int)
    (hZ : 0 < Z) (hrp : 0 ≤ rp) (hlt : rp < rt)
    (hcap : Z * (Z + rt) ≤ (Z + rp) * (Z + rc)) :
    0 < rc := by
  by_contra h
  push_neg at h
  nlinarith [mul_pos hZ (sub_pos.2 hlt), mul_nonneg (by linarith : (0:Int) ≤ Z + rp) (by linarith : (0:Int) ≤ -rc)]
