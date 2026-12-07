-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.original_population_downward_chernoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:26:52.897075+00:00
-- url     : https://prove2.me/submissions/07406e0b-f03f-4de3-9fbd-59950757e88f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open Kyprianou.Ch10
set_option autoImplicit false

private theorem finite_left_state_laplace_le (q a : Time) (z : Mass) (hz : (a : Mass) ≤ z) :
    expNegMass q z ≤ ENNReal.ofReal (Real.exp (-((q : ℝ) * (a : ℝ)))) := by
  by_cases ht : z = ⊤
  · simp [expNegMass,ht]
  simp only [expNegMass,ht,if_false]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have H := ENNReal.toReal_mono ht hz
  rw [ENNReal.coe_toReal] at H
  exact neg_le_neg (mul_le_mul_of_nonneg_left H q.coe_nonneg)

private theorem measurable_extended_laplace_test (q : Time) : Measurable (expNegMass q) :=
  Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul ENNReal.measurable_toReal).neg))

private theorem downward_transition_chernoff
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (h q a b m : Time) (k : Time) (hm : a ≤ m)
    (hL : laplace Y m h q = expNegMass k (m : Mass)) :
    Y.law m {w | Y.process h w ≤ (b : Mass)} ≤
      ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ) - (k : ℝ)*(a : ℝ))) := by
  let P := Y.law m
  let A := {w | Y.process h w ≤ (b : Mass)}
  let F (z : ℝ) := ENNReal.ofReal (Real.exp z)
  let c := F ((q : ℝ)*(b : ℝ))
  have hA : MeasurableSet A := measurableSet_le (Y.measurable_coordinate h) measurable_const
  have hf : Measurable (fun w => expNegMass q (Y.process h w)) :=
    (measurable_extended_laplace_test q).comp (Y.measurable_coordinate h)
  have hPoint (w : Ω) : A.indicator (fun _ => (1 : Mass)) w ≤
      c * expNegMass q (Y.process h w) := by
    by_cases hw : w ∈ A
    · have hZ : Y.process h w ≤ (b : Mass) := hw
      have hF : Y.process h w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hZ
      have hR := ENNReal.toReal_mono ENNReal.coe_ne_top hZ
      rw [ENNReal.coe_toReal] at hR
      rw [indicator_of_mem hw,expNegMass,if_neg hF]
      change (1 : Mass) ≤ ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ))) *
        ENNReal.ofReal (Real.exp (-((q : ℝ)*(Y.process h w).toReal)))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      apply Real.one_le_exp_iff.mpr
      linarith [mul_le_mul_of_nonneg_left hR q.coe_nonneg]
    · simp [indicator_of_notMem hw]
  calc
    _ = ∫⁻ w, A.indicator (fun _ => (1 : Mass)) w ∂P := by
      rw [lintegral_indicator hA,lintegral_const, Measure.restrict_apply_univ,one_mul]
    _ ≤ ∫⁻ w, c * expNegMass q (Y.process h w) ∂P := lintegral_mono hPoint
    _ = c * expNegMass k (m : Mass) := by rw [lintegral_const_mul c hf]; exact congrArg (c * ·) hL
    _ ≤ c * F (-((k : ℝ)*(a : ℝ))) :=
      mul_le_mul' le_rfl (finite_left_state_laplace_le k a (m : Mass) (ENNReal.coe_le_coe.mpr hm))
    _ = _ := by
      change ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ))) *
        ENNReal.ofReal (Real.exp (-((k : ℝ)*(a : ℝ)))) = _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, sub_eq_add_neg]

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x s h q a b : Time) :
    Y.law x ({w | (a : Mass) ≤ Y.process s w} ∩ {w | Y.process (s+h) w ≤ (b : Mass)}) ≤
      ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ) - ((u h q).toNNReal : ℝ)*(a : ℝ))) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let A := {w | (a : Mass) ≤ Y.process s w}
  let B : Set Mass := Iic (b : Mass)
  let c := ENNReal.ofReal (Real.exp ((q : ℝ)*(b : ℝ) - ((u h q).toNNReal : ℝ)*(a : ℝ)))
  have hA : MeasurableSet A := measurableSet_le measurable_const (Y.measurable_coordinate s)
  have hHist : MeasurableSet[naturalPast Y s] A :=
    measurableSet_le measurable_const ((Kyprianou.Ch10.Grey.population_natural_past Y).2.2 s s le_rfl)
  have hMark := hM s h x A B hHist measurableSet_Iic
  calc
    _ = ∫⁻ w in A, extendedTransition Y h (Y.process s w) B ∂P := hMark
    _ ≤ ∫⁻ w in A, c ∂P := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with w hw
      let z := Y.process s w
      change extendedTransition Y h z B ≤ c
      by_cases hz : z = ⊤
      · have hb : (⊤ : Mass) ∉ B := by simp [B]
        simp [extendedTransition,hz,Measure.dirac_apply' _ measurableSet_Iic,hb]
      · have hm : a ≤ z.toNNReal := ENNReal.coe_le_coe.mp (by rw [ENNReal.coe_toNNReal hz]; exact hw)
        rw [extendedTransition,if_neg hz,transition,Measure.map_apply (Y.measurable_coordinate h) measurableSet_Iic]
        exact downward_transition_chernoff Y h q a b z.toNNReal (u h q).toNNReal hm (hLap _ _ _)
    _ ≤ c := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      exact mul_le_of_le_one_right' ((measure_mono (subset_univ A)).trans_eq measure_univ)
