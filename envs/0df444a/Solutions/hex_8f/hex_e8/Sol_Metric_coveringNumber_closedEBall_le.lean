-- Prove2me | solution 1 for Metric.coveringNumber_closedEBall_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:21:15.926065+00:00
-- url     : https://prove2.me/submissions/b5f4a2de-e750-4aaa-a58b-3695c3dc58b9

import Definitions.hex_b5.hex_bd.Def_SourceProof_611abe6e3f40f9fc7be9000d
import Definitions.hex_96.hex_26.Def_BrownianMotion_Auxiliary_MeasureTheory_F000_BM8fd8dc52
import Definitions.hex_25.hex_9d.Def_BrownianMotion_Auxiliary_MeasureTheory_F001_BM8fd8dc52
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covering and packing numbers

### References
- Vershynin, High-Dimensional Probability (section 4.2)
-/


open EMetric Set Metric
open scoped ENNReal NNReal

section PseudoEMetricSpace

variable {E : Type*} [PseudoEMetricSpace E] {r ε ε' : ℝ≥0} {A B C : Set E}

end PseudoEMetricSpace



open MeasureTheory Measure

open Metric

section Measure

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {ε : ℝ≥0} {A C : Set E}

end Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ε : ℝ≥0}


theorem solution (ε : ℝ≥0) (x : E) (r : ℝ≥0) :
    (coveringNumber ε (closedEBall x r) : ℝ≥0∞)
      ≤ (2 * r / (ε : ℝ≥0∞) + 1) ^ Module.finrank ℝ E := by
  first
  | exact Prove2MeSourceProof.h_611abe6e3f40f9fc7be9000d
  | apply Prove2MeSourceProof.h_611abe6e3f40f9fc7be9000d <;> assumption
