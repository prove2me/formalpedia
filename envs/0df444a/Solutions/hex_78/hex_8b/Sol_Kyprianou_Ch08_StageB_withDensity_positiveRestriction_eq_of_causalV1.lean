-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.withDensity_positiveRestriction_eq_of_causalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:20.462501+00:00
-- url     : https://prove2.me/submissions/d3ed85f1-262d-4605-9864-d590d0d5b7db

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem solution (κ : ℝ→ℝ)
    (hκz : ∀ x ≤ 0, κ x = 0) :
    (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (κ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (κ x)) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  congr 1
  funext x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hκz x (le_of_not_gt hx), ENNReal.ofReal_zero]
