-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalGeometricMeanOne
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:21:34.787202+00:00
-- url     : https://prove2.me/submissions/e3ad4a4a-4c55-43ab-ae6d-3262ba254c36

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal Topology BigOperators

theorem solution
    {q : Real} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (1 - q) * ∑' i, q ^ i = 1 := by
  have hsum : ∑' i, q ^ i = (1 - q)⁻¹ :=
    tsum_geometric_of_lt_one hq0 hq1
  have hpos : (0 : Real) < 1 - q := by linarith
  have hne : (1 : Real) - q ≠ 0 := ne_of_gt hpos
  rw [hsum, mul_inv_cancel₀ hne]
