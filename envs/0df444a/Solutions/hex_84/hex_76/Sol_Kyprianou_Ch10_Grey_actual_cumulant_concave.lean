-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_concave
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:18:27.33572+00:00
-- url     : https://prove2.me/submissions/6462f4e5-1767-4477-87b6-911386ef2a6f

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
set_option autoImplicit false
open Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology

private theorem finite_measure_cumulant_concave
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hm : Measurable X) (hn : ∀ w, 0 ≤ X w)
    (U : ℝ → ℝ)
    (hU : ∀ q ≥ 0, (∫ w, Real.exp (-(q * X w)) ∂μ) = Real.exp (-(U q))) :
    ConcaveOn ℝ (Ici 0) U := by
  have hI (q : ℝ) (hq : 0 ≤ q) : Integrable (fun w => Real.exp (-(q * X w))) μ := by
    apply (integrable_const (1 : ℝ)).mono' ((hm.const_mul q).neg.exp).aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hq (hn w))
  have hN (q : ℝ) (hq : 0 ≤ q) (c : ℝ) :
      (∫ w, Real.exp (c - q * X w) ∂μ) = Real.exp (c - U q) := by
    simp only [sub_eq_add_neg, Real.exp_add]
    rw [integral_const_mul, hU q hq]
  have hNI (q : ℝ) (hq : 0 ≤ q) (c : ℝ) :
      Integrable (fun w => Real.exp (c - q * X w)) μ := by
    simp only [sub_eq_add_neg, Real.exp_add]
    exact (hI q hq).const_mul _
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * U x + b * U y ≤ U (a*x + b*y)
  have hq : 0 ≤ a*x + b*y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hpt (w : Ω) : Real.exp ((a * U x + b * U y) - (a*x + b*y)*X w) ≤
      a * Real.exp (U x - x * X w) + b * Real.exp (U y - y * X w) := by
    rw [show (a * U x + b * U y) - (a*x + b*y)*X w =
      a * (U x - x * X w) + b * (U y - y * X w) by ring]
    exact convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab
  have hExp := integral_mono (hNI _ hq _) (((hNI x hx _).const_mul a).add
    ((hNI y hy _).const_mul b)) hpt
  simp only [Pi.add_apply] at hExp
  rw [hN _ hq _, integral_add ((hNI x hx _).const_mul a) ((hNI y hy _).const_mul b),
    integral_const_mul, integral_const_mul, hN x hx, hN y hy,
    sub_self, sub_self, Real.exp_zero, mul_one, mul_one, hab, Real.exp_le_one_iff] at hExp
  exact sub_nonpos.mp hExp



theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u) (t : Time) :
    ConcaveOn ℝ (Ici 0) (fun q : ℝ => (u t q.toNNReal : ℝ)) := by
  letI := Y.probability 1
  let S := {w | Y.process t w ≠ ⊤}
  have hS : MeasurableSet S := ((measurableSet_singleton ⊤).preimage
    (Y.measurable_coordinate t)).compl
  let μ := (Y.law 1).restrict S
  let X := fun w => (Y.process t w).toReal
  have hX : Measurable X := ENNReal.measurable_toReal.comp (Y.measurable_coordinate t)
  let A := fun q : ℝ => ∫ w, Real.exp (-(q * X w)) ∂μ
  have hE (q : ℝ) (hq : 0 ≤ q) : A q = Real.exp (-(u t q.toNNReal : ℝ)) := by
    have hKernel : Measurable (fun w => expNegMass q.toNNReal (Y.process t w)) := by
      unfold expNegMass
      exact Measurable.ite ((measurableSet_singleton ⊤).preimage (Y.measurable_coordinate t))
        measurable_const (ENNReal.measurable_ofReal.comp ((hX.const_mul _).neg.exp))
    have hFinite : ∀ᵐ w ∂Y.law 1, expNegMass q.toNNReal (Y.process t w) < ∞ :=
      Eventually.of_forall fun w => by unfold expNegMass; split <;> simp
    have hiR := integral_toReal hKernel.aemeasurable hFinite
    have hUnit := hu 1 t q.toNNReal
    simp only [expNegMass, ENNReal.coe_one, ENNReal.one_ne_top, if_false,
      ENNReal.toReal_one, mul_one] at hUnit
    have hh : (∫⁻ w, expNegMass q.toNNReal (Y.process t w) ∂Y.law 1).toReal =
        Real.exp (-(u t q.toNNReal : ℝ)) := by
      change (laplace Y 1 t q.toNNReal).toReal = _
      rw [hUnit, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hh] at hiR
    change (∫ w in S, Real.exp (-(q * X w)) ∂Y.law 1) = _
    rw [← hiR, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [] with w
    change S.indicator (fun w => Real.exp (-(q * X w))) w = _
    by_cases he : Y.process t w = ⊤
    · have hs : w ∉ S := fun h => h he
      rw [indicator_of_notMem hs]
      simp [expNegMass, he]
    · have hs : w ∈ S := he
      rw [indicator_of_mem hs]
      simp only [expNegMass, he, if_false, ENNReal.toReal_ofReal (Real.exp_pos _).le,
        Real.coe_toNNReal _ hq, X]
  exact finite_measure_cumulant_concave μ X hX (fun _ => ENNReal.toReal_nonneg) _ hE
