-- Prove2me | solution 1 for Metric.measure_div_le_coveringNumber
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:06:15.541987+00:00
-- url     : https://prove2.me/submissions/6db73b75-da22-419d-82b1-36b76f763b6c

import Theorems.hex_26.hex_a0.Thm_Metric_measure_div_le_externalCoveringNumber
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Tactic.NormNum

/-
The measure estimates follow Rémy Degenne's BrownianMotion/Continuity/CoveringNumber.lean
at revision 8fd8dc52830cdd07cf9cc8eadd533e284425fa6f (Apache-2.0).
-/

open Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

theorem solution (A : Set E) (hε : ε ≠ 0) :
    μ A / μ (closedEBall (0 : E) ε) ≤ coveringNumber ε A :=
  (Metric.measure_div_le_externalCoveringNumber μ A hε).trans
    (ENat.toENNReal_le.mpr (externalCoveringNumber_le_coveringNumber ε A))

