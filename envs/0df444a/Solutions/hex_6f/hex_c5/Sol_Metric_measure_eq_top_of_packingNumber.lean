-- Prove2me | solution 1 for Metric.measure_eq_top_of_packingNumber
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T13:46:00.190696+00:00
-- url     : https://prove2.me/submissions/1a0f07fc-a239-469b-aef7-7e0674ce7380

import Theorems.hex_0e.hex_19.Thm_Metric_packingNumber_mul_le_measure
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

theorem solution (A : Set E) (hε : ε ≠ 0) (h : packingNumber ε A = ⊤) :
    μ (A + closedEBall (0 : E) (ε / 2)) = ∞ := by
  have hrad : (ε : ℝ≥0∞) / 2 ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast hε, by norm_num⟩
  have hmass := (measure_closedEBall_pos μ (0 : E) hrad).ne'
  have hle := Metric.packingNumber_mul_le_measure μ A ε
  rwa [h, ENat.toENNReal_top, ENNReal.top_mul hmass, top_le_iff] at hle

