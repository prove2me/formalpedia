-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.terminal_deficit_observed_bands
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T07:27:33.342542+00:00
-- url     : https://prove2.me/submissions/4cd7629b-8834-4cc3-94dd-97c3f9878e32

import Mathlib.MeasureTheory.Measure.WithDensity
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

private theorem actual_branching_past_laplace_from_cumulant
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q =
      expNegMass (u (t:ℝ) q).toNNReal (x : Mass))
    (x s t q : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A) :
    (∫⁻ w in A, expNegMass q (Y.process (s+t) w) ∂Y.law x) =
      ∫⁻ w in A, expNegMass (u (t:ℝ) q).toNNReal (Y.process s w) ∂Y.law x := by
  let e (r : Time) := expNegMass r
  have he (r : Time) : Measurable (e r) := by
    exact Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ENNReal.measurable_toReal).neg))
  let P := (Y.law x).restrict A
  have hK := Kyprianou.Ch10.Grey.actual_population_transition_kernel Y hB t
  have hMark := Kyprianou.Ch10.Grey.population_markov_restricted_law Y hB hM x s t A hA
  have hOne (m : Mass) :
      ∫⁻ z, e q z ∂extendedTransition Y t m = e (u (t:ℝ) q).toNNReal m := by
    by_cases hm : m = ⊤
    · simp [hm,extendedTransition,e,expNegMass,lintegral_dirac]
    · rw [extendedTransition,if_neg hm,transition,lintegral_map (he q) (Y.measurable_coordinate t)]
      change laplace Y m.toNNReal t q = _
      rw [hLap,ENNReal.coe_toNNReal hm]
  change (∫⁻ w, e q (Y.process (s+t) w) ∂P) = _
  calc
    _ = ∫⁻ m, e q m ∂P.map (Y.process (s+t)) :=
      (lintegral_map (he q) (Y.measurable_coordinate _)).symm
    _ = ∫⁻ m, e q m ∂((P.map (Y.process s)).bind (extendedTransition Y t)) := by rw [hMark]
    _ = ∫⁻ m, (∫⁻ z, e q z ∂extendedTransition Y t m) ∂P.map (Y.process s) :=
      Measure.lintegral_bind hK.aemeasurable (he q).aemeasurable
    _ = ∫⁻ m, e (u (t:ℝ) q).toNNReal m ∂P.map (Y.process s) := by
      apply lintegral_congr
      exact hOne
    _ = _ := lintegral_map (he _) (Y.measurable_coordinate _)

private theorem laplace_weight_le_one (q : Time) (z : Mass) : expNegMass q z ≤ 1 := by
  by_cases hz : z = ⊤
  · simp [expNegMass,hz]
  simp only [expNegMass,hz,if_false]
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

private theorem observed_small_deficit (q e : Time) (z : Mass) (hz : z ≤ e) (hq : q ≤ 2) :
    1-expNegMass q z ≤ ENNReal.ofReal (2*(e : ℝ)) := by
  have ht : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hz
  have hzr := ENNReal.toReal_mono ENNReal.coe_ne_top hz
  rw [ENNReal.coe_toReal] at hzr
  simp only [expNegMass,ht,if_false]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hq' := NNReal.coe_le_coe.mpr hq
  have hb : (q : ℝ) * z.toReal ≤ 2*(e : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hzr q.coe_nonneg).trans ?_
    exact mul_le_mul_of_nonneg_right (by simpa only [NNReal.coe_ofNat] using hq') e.coe_nonneg
  linarith [Real.add_one_le_exp (-((q : ℝ)*z.toReal))]

private theorem observed_high_deficit (q a : Time) (z : Mass) (hz : (a : Mass) ≤ z)
    (hq : (1/2 : Time) ≤ q) :
    ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) ≤ 1-expNegMass q z := by
  by_cases ht : z = ⊤
  · simp only [expNegMass,ht,if_pos,tsub_zero]
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_nonneg (-((a : ℝ)/2))])
  have hzr := ENNReal.toReal_mono ht hz
  rw [ENNReal.coe_toReal] at hzr
  simp only [expNegMass,ht,if_false]
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hq' : (1/2 : ℝ) ≤ q := by exact_mod_cast hq
  have hmul : (a : ℝ)/2 ≤ (q : ℝ)*z.toReal := by
    have H := (mul_le_mul_of_nonneg_left hzr q.coe_nonneg)
    have H' := mul_le_mul_of_nonneg_right hq' a.coe_nonneg
    linarith
  linarith [Real.exp_le_exp.mpr (neg_le_neg hmul)]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (u : ℝ → Time → ℝ)
    (hLap : ∀ (x t q : Time), laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass))
    (x s h a e : Time) (A : Set Ω)
    (hA : MeasurableSet[naturalPast Y s] A)
    (hlo : (1/2 : Time) ≤ (u h 1).toNNReal) (hhi : (u h 1).toNNReal ≤ 2) :
    let Q := (Y.law x).withDensity (fun w => 1-expNegMass 1 (Y.process (s+h) w))
    ((∀ w ∈ A, Y.process s w ≤ (e : Mass)) → Q A ≤ ENNReal.ofReal (2*(e : ℝ)) * Y.law x A) ∧
    ((∀ w ∈ A, (a : Mass) ≤ Y.process s w) → ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) *
      Y.law x A ≤ Q A) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let q := (u h 1).toNNReal
  have hAm : MeasurableSet A := (Kyprianou.Ch10.Grey.population_natural_past Y).2.1 s A hA
  have hMeas (r : Time) : Measurable (expNegMass r) :=
    Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ENNReal.measurable_toReal).neg))
  have hFin (r t : Time) : (∫⁻ w in A, expNegMass r (Y.process t w) ∂P) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_ne_top P A)
    calc
      _ ≤ ∫⁻ _ in A, (1 : Mass) ∂P := lintegral_mono (fun w => laplace_weight_le_one r _)
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ,one_mul]
  have hId : ((Y.law x).withDensity (fun w => 1-expNegMass 1 (Y.process (s+h) w))) A =
      ∫⁻ w in A, 1-expNegMass q (Y.process s w) ∂P := by
    rw [withDensity_apply _ hAm]
    have hSub (r t : Time) :
        (∫⁻ w in A, 1-expNegMass r (Y.process t w) ∂P) =
          (∫⁻ _ in A, (1 : Mass) ∂P) - ∫⁻ w in A, expNegMass r (Y.process t w) ∂P := by
      exact lintegral_sub (μ := P.restrict A) (f := fun _ => 1)
        (g := fun w => expNegMass r (Y.process t w))
        ((hMeas r).comp (Y.measurable_coordinate t)) (hFin r t)
        (Eventually.of_forall fun w => laplace_weight_le_one r _)
    change (∫⁻ w in A, 1-expNegMass 1 (Y.process (s+h) w) ∂P) = _
    rw [hSub 1 (s+h),hSub q s]
    exact congrArg (fun z => (∫⁻ _ in A, (1:Mass) ∂P) - z)
      (actual_branching_past_laplace_from_cumulant Y hB hM u hLap x s h 1 A hA)
  dsimp only
  rw [hId]
  constructor
  · intro h
    calc
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal (2*(e : ℝ)) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hAm] with w hw
        exact observed_small_deficit q e _ (h w hw) hhi
      _ = _ := by rw [lintegral_const,Measure.restrict_apply_univ]
  · intro h
    calc
      _ = ∫⁻ _ in A, ENNReal.ofReal (1-Real.exp (-((a : ℝ)/2))) ∂P := by
        rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hAm] with w hw
        exact observed_high_deficit q a _ (h w hw) hlo
