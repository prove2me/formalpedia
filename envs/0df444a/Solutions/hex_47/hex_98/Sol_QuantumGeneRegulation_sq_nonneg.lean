-- Prove2me | solution 1 for QuantumGeneRegulation.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:58:53.569588+00:00
-- url     : https://prove2.me/submissions/7fc60713-8cb3-4548-b02b-0c809a843ada

import Mathlib.Tactic.Linarith
theorem solution (x : Int) : 0 ≤ x * x := by nlinarith [sq_nonneg x]
