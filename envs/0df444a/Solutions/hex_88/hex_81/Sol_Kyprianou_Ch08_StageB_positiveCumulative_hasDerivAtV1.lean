-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positiveCumulative_hasDerivAtV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:42.832346+00:00
-- url     : https://prove2.me/submissions/55b2141a-064b-4180-a6c3-6924f442c255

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

theorem solution (U R : ℝ → ℝ) (c : ℝ)
    (hRmeas : Measurable R) (hRc : ContinuousOn R (Ioi (0 : ℝ)))
    (hRI : ∀ x > 0, IntervalIntegrable R volume 0 x)
    (hU : ∀ x > 0, U x = c + ∫ y in (0 : ℝ)..x, R y) :
    ∀ x > 0, HasDerivAt U (R x) x := by
  intro x hx
  have hRcAt := hRc.continuousAt (Ioi_mem_nhds hx)
  have hh := (integral_hasDerivAt_right (hRI x hx)
    hRmeas.stronglyMeasurable.stronglyMeasurableAtFilter hRcAt).const_add c
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hU y hy
