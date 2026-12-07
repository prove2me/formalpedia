-- Prove2me | solution 2 for AvramDividend.Classical.causal_weighted_BCF_extension_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:57:28.679748+00:00
-- url     : https://prove2.me/submissions/2f54b6f8-0ffc-481b-916f-2262ef3a12e2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open AvramDividend.Classical
open scoped NNReal ENNReal
theorem solution
    (f : BoundedContinuousFunction ℝ≥0 ℝ) (w : ℝ) :
    Continuous (fun x : ℝ => Real.exp (w * x) *
      f ⟨max x 0, le_max_right x 0⟩) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
