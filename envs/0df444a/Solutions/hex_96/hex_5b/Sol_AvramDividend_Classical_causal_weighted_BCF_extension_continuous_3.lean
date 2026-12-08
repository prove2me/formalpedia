-- Prove2me | solution 3 for AvramDividend.Classical.causal_weighted_BCF_extension_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:16.405199+00:00
-- url     : https://prove2.me/submissions/387070c9-5115-479b-a098-aefa4021e2ed

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open AvramDividend.Classical
open scoped NNReal ENNReal
theorem solution
    (f : BoundedContinuousFunction ℝ≥0 ℝ) (w : ℝ) :
    Continuous (fun x : ℝ => Real.exp (w * x) *
      f ⟨max x 0, le_max_right x 0⟩) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Real.exp; try unfold max; try unfold le_max_right; first | fun_prop | continuity | measurability | simp_all | aesop)
