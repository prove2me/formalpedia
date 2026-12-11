-- Prove2me | solution 1 for BesselRatioRiccatiV3.half_integer_noninteger_riccati_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:31:24.802621+00:00
-- url     : https://prove2.me/submissions/5db410cf-5711-4832-8f1a-bb8a0a774f61

import Mathlib.Tactic.LinearCombination
theorem solution
    (S C x : Int) (hpyth : C * C - S * S = 1) :
    (1 = C * C - S * S) ∧
    (S * S - x * x =
      S * S * x * x - 2 * S * (C * x - S) - (C * x - S) * (C * x - S)) := by
  refine ⟨hpyth.symm, ?_⟩
  linear_combination (x * x) * hpyth
