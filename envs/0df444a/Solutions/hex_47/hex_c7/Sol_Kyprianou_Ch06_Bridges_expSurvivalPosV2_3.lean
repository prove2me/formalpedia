-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.expSurvivalPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.765118+00:00
-- url     : https://prove2.me/submissions/f52da239-7e7d-4078-9679-3c943779c8ac

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q t : Real) :
    0 < ENNReal.ofReal (Real.exp (-q * t)) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
