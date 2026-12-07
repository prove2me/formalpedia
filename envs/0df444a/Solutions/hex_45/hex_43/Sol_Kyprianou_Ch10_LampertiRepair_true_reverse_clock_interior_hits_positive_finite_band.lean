-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.true_reverse_clock_interior_hits_positive_finite_band
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:24:32.700261+00:00
-- url     : https://prove2.me/submissions/0c69bbad-2b98-45b6-b9c3-725607aee4d5

import Theorems.hex_ef.hex_5d.Thm_Kyprianou_Ch10_LampertiRepair_true_stopped_reverse_clock_recovers_truncated_operational_time
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false


private theorem actual_population_occupation_agrees_with_a_clipped_primitive_before_exit
    {Ω : Type*} (Y : Time → Ω → Mass) (ω : Ω)
    (w : ℝ → ℝ≥0) (b : Time)
    (hw : ∀ a z : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a z)
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal ω = w r) :
    ∀ t : Time, t ≤ b →
      Clock.occupation Y ω t = ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ)) := by
  intro t ht
  change (∫⁻ r in Icc (0 : ℝ) (t : ℝ), Y r.toNNReal ω) =
    ENNReal.ofReal (∫ r in 0..(t : ℝ), (w r : ℝ))
  have hμ : (volume : Measure ℝ).restrict (Icc 0 (t : ℝ)) =
      volume.restrict (Ioo 0 (t : ℝ)) :=
    Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ := volume)).symm
  calc
    _ = ∫⁻ r in Icc (0 : ℝ) (t : ℝ), (w r : ℝ≥0∞) := by
      rw [hμ]
      apply lintegral_congr_ae
      apply (ae_restrict_iff' measurableSet_Ioo).mpr
      exact Filter.Eventually.of_forall (fun r hr =>
        hAgree r ⟨hr.1, hr.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩)
    _ = _ := by
      rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm,
        intervalIntegral.integral_of_le NNReal.zero_le_coe]
      have hfi := (hw 0 (t : ℝ)).1
      have hh := ofReal_integral_eq_lintegral_ofReal hfi
        (Filter.Eventually.of_forall (fun r => show 0 ≤ (w r : ℝ) from NNReal.zero_le_coe))
      simpa only [ENNReal.ofReal_coe_nnreal] using hh.symm

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω)
    (clip : ℝ → ℝ≥0) (b : Time) (hclip : Measurable clip)
    (hi : ∀ a z : ℝ, IntervalIntegrable (fun r => (clip r : ℝ)) volume a z)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (clip r : ℝ))
    (hAgree : ∀ r ∈ Ioo (0 : ℝ) (b : ℝ), Y r.toNNReal w = clip r)
    (s : ℝ) (hs : 0 < s) (hSb : ENNReal.ofReal s < Clock.occupation Y w b) :
    let a := (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal
    0 < a ∧ a < b ∧ Y a w = (clip (a : ℝ) : Mass) := by
  let a := (min (Clock.inverse (Clock.occupation Y w) (ENNReal.ofReal s)) (b : Mass)).toNNReal
  let u := s.toNNReal
  have hu : (u : Mass) = ENNReal.ofReal s := rfl
  have hC : Clock.occupation Y w a = ENNReal.ofReal s := by
    have H := Kyprianou.Ch10.LampertiRepair.true_stopped_reverse_clock_recovers_truncated_operational_time Y w clip b hclip hi δ hδ hpos hAgree u
    rw [hu,min_eq_left hSb.le] at H
    exact H
  have ha : a ≤ b := by
    simpa only [a,ENNReal.toNNReal_coe] using
      ENNReal.toNNReal_mono (b := (b : Mass)) ENNReal.coe_ne_top (min_le_right _ _)
  have h0 : Clock.occupation Y w 0 = 0 := by
    rw [actual_population_occupation_agrees_with_a_clipped_primitive_before_exit
      Y w clip b hi hAgree 0 zero_le]
    simp
  have hPos : 0 < a := by
    by_contra! h
    have e : a = 0 := le_antisymm h bot_le
    rw [e,h0] at hC
    exact (ENNReal.ofReal_pos.mpr hs).ne' hC.symm
  have hLt : a < b := by
    by_contra! h
    have e : a = b := le_antisymm ha h
    rw [e] at hC
    exact hSb.ne hC.symm
  have hEq := hAgree (a : ℝ) ⟨NNReal.coe_pos.mpr hPos, NNReal.coe_lt_coe.mpr hLt⟩
  rw [Real.toNNReal_coe] at hEq
  exact ⟨hPos,hLt,hEq⟩
