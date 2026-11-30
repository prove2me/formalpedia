-- Prove2me | solution 1 for Metric.coveringNumber_closedEBall_ge
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:15:26.657639+00:00
-- url     : https://prove2.me/submissions/96bb7219-2b8b-4531-96f4-67177ca116d9

import Theorems.hex_5f.hex_e5.Thm_Metric_measure_div_le_coveringNumber
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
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

section BallCovers

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem closedEBall_measure_ratio [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (x : F) (r e : ℝ≥0) (he0 : e ≠ 0) :
    ν (closedEBall x r) / ν (closedEBall (0 : F) e) =
      ((r : ℝ≥0∞) / (e : ℝ≥0∞)) ^ Module.finrank ℝ F := by
  have hunit0 : ν (ball (0 : F) 1) ≠ 0 := (measure_ball_pos ν _ one_pos).ne'
  have hunitTop : ν (ball (0 : F) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hr := Measure.addHaar_closedBall ν x (r := (r : ℝ)) r.2
  have he := Measure.addHaar_closedBall ν (0 : F) (r := (e : ℝ)) e.2
  simp only [Metric.closedEBall_coe, hr, he, ENNReal.mul_div_mul_right _ _ hunit0 hunitTop]
  let k := Module.finrank ℝ F
  have convert_pow (a : ℝ≥0) : ENNReal.ofReal ((a : ℝ) ^ k) = ((a ^ k : ℝ≥0) : ℝ≥0∞) := by
    rw [← NNReal.coe_pow, ENNReal.ofReal_coe_nnreal]
  change ENNReal.ofReal ((r : ℝ) ^ k) / ENNReal.ofReal ((e : ℝ) ^ k) =
    ((r : ℝ≥0∞) / (e : ℝ≥0∞)) ^ k
  simp only [convert_pow, ← ENNReal.coe_pow, ← ENNReal.coe_div he0,
    ← ENNReal.coe_div (pow_ne_zero k he0), div_pow]

theorem solution (ε : ℝ≥0) (x : F) {r : ℝ≥0} (hr : r ≠ 0) :
    ((r / ε) ^ Module.finrank ℝ F : ℝ≥0∞) ≤ coveringNumber ε (closedEBall x r) := by
  borelize F
  obtain _ | _ := subsingleton_or_nontrivial F
  · simp only [Module.finrank_zero_of_subsingleton, pow_zero]
    norm_cast
    simp [Order.one_le_iff_pos]
  obtain rfl | hε := eq_or_ne ε 0
  · simp only [coveringNumber_zero]
    rw [Set.encard_eq_top]
    · simp
    · exact infinite_of_mem_nhds x (Metric.closedEBall_mem_nhds x (mod_cast hr.bot_lt))
  have h := Metric.measure_div_le_coveringNumber (Module.finBasis ℝ F).addHaar (closedEBall x r) hε
  rwa [closedEBall_measure_ratio _ _ _ _ hε] at h


end BallCovers
