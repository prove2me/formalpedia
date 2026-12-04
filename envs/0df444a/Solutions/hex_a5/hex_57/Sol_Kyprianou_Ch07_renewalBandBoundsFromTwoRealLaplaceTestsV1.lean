-- Prove2me | solution 1 for Kyprianou.Ch07.renewalBandBoundsFromTwoRealLaplaceTestsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:00:04.825289+00:00
-- url     : https://prove2.me/submissions/d7e96401-6558-4308-b609-79676bd4510b

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped NNReal ENNReal

set_option autoImplicit false


/-- If the exponential Laplace test at twice the rate is at least half that
at the original rate, the half-open renewal band is comparable to the
original test. Finiteness of the band follows from integrability at the
original rate. No probabilistic model is needed. -/
theorem solution
    (U : Measure NNReal) (x : NNReal) (hx : 0 < x)
    (hI : Integrable (fun y : NNReal => Real.exp (-((y : ℝ) / (x : ℝ)))) U)
    (hTwo : (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) / 2 ≤
      ∫ y : NNReal, Real.exp (-(2 * (y : ℝ) / (x : ℝ))) ∂U) :
    U (Iio x) < ⊤ ∧
      (1 / 2 - Real.exp (-1)) *
        (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) ≤ U.real (Iio x) ∧
      U.real (Iio x) ≤ Real.exp 1 *
        (∫ y : NNReal, Real.exp (-((y : ℝ) / (x : ℝ))) ∂U) := by
  let s : Set NNReal := Iio x
  let f (y : NNReal) : ℝ := Real.exp (-((y : ℝ) / (x : ℝ)))
  let k : NNReal → ℝ := s.indicator (fun _ => 1)
  let c : ℝ := Real.exp (-1)
  let e : ℝ := Real.exp 1
  have hs : MeasurableSet s := measurableSet_Iio
  have hx' : 0 < (x : ℝ) := NNReal.coe_pos.mpr hx
  have hfm : Measurable f :=
    (Real.continuous_exp.comp ((NNReal.continuous_coe.div_const (x : ℝ)).neg)).measurable
  have hf0 (y : NNReal) : 0 ≤ f y := (Real.exp_pos _).le
  have hf1 (y : NNReal) : f y ≤ 1 := by
    change Real.exp (-((y : ℝ) / (x : ℝ))) ≤ 1
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr (div_nonneg (NNReal.zero_le_coe) hx'.le)
  have hInside (y : NNReal) (hy : y ∈ s) : c ≤ f y := by
    change Real.exp (-1) ≤ Real.exp (-((y : ℝ) / (x : ℝ)))
    rw [Real.exp_le_exp]
    apply neg_le_neg
    apply (div_le_iff₀ hx').2
    simpa only [one_mul] using (NNReal.coe_le_coe.mpr (show y ≤ x from (show y < x from hy).le))
  have hOutside (y : NNReal) (hy : y ∉ s) : f y ≤ c := by
    change Real.exp (-((y : ℝ) / (x : ℝ))) ≤ Real.exp (-1)
    rw [Real.exp_le_exp]
    apply neg_le_neg
    apply (le_div_iff₀ hx').2
    simpa only [one_mul] using (NNReal.coe_le_coe.mpr (not_lt.mp (show ¬ y < x from hy)))
  have hce : e * c = 1 := by
    change Real.exp 1 * Real.exp (-1) = 1
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hk0 (y : NNReal) : 0 ≤ k y := by
    by_cases hy : y ∈ s <;> simp [k, hy]
  have hdomUpper (y : NNReal) : k y ≤ e * f y := by
    by_cases hy : y ∈ s
    · have hky : k y = 1 := by simp [k, hy]
      rw [hky, ← hce]
      exact mul_le_mul_of_nonneg_left (hInside y hy) he0
    · have hky : k y = 0 := by simp [k, hy]
      rw [hky]
      exact mul_nonneg he0 (hf0 y)
  have hik : Integrable k U := by
    have hkm : Measurable k := measurable_const.indicator hs
    refine (hI.const_mul e).mono' hkm.aestronglyMeasurable (Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hk0 y)]
    exact hdomUpper y
  have hfinite : U s < ⊤ := by
    have hb : IntegrableOn (fun _ : NNReal => (1 : ℝ)) s U :=
      (integrable_indicator_iff hs).mp hik
    rcases (integrableOn_const_iff (μ := U) (s := s)).mp hb with hn | hf
    · simp at hn
    · exact hf
  have hK : (∫ y, k y ∂U) = U.real s := by
    simpa only [k, smul_eq_mul, mul_one] using
      (integral_indicator_const (μ := U) (1 : ℝ) hs)
  have hUpper : U.real s ≤ e * (∫ y, f y ∂U) := by
    have hu := integral_mono hik (hI.const_mul e) hdomUpper
    rwa [hK, integral_const_mul] at hu
  have hSq : Integrable (fun y => f y * f y) U := by
    refine hI.mono' (hfm.mul hfm).aestronglyMeasurable (Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 y) (hf0 y))]
    exact (mul_le_mul_of_nonneg_left (hf1 y) (hf0 y)).trans_eq (mul_one _)
  have hdomLower (y : NNReal) : f y * f y ≤ k y + c * f y := by
    by_cases hy : y ∈ s
    · have hky : k y = 1 := by simp [k, hy]
      rw [hky]
      exact ((mul_le_mul_of_nonneg_left (hf1 y) (hf0 y)).trans_eq (mul_one _)).trans
        ((hf1 y).trans (le_add_of_nonneg_right (mul_nonneg hc0 (hf0 y))))
    · have hky : k y = 0 := by simp [k, hy]
      rw [hky, zero_add]
      exact mul_le_mul_of_nonneg_right (hOutside y hy) (hf0 y)
  have hLower :
      (∫ y, f y * f y ∂U) ≤ U.real s + c * (∫ y, f y ∂U) := by
    have hcI : Integrable (fun y => c * f y) U := hI.const_mul c
    have hAdd : Integrable (fun y => k y + c * f y) U := hik.add hcI
    have hl : (∫ y, f y * f y ∂U) ≤ ∫ y, k y + c * f y ∂U :=
      integral_mono hSq hAdd hdomLower
    rwa [integral_add hik hcI, hK, integral_const_mul] at hl
  have hSqEq (y : NNReal) :
      f y * f y = Real.exp (-(2 * (y : ℝ) / (x : ℝ))) := by
    dsimp [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hTwo' : (∫ y, f y ∂U) / 2 ≤ ∫ y, f y * f y ∂U := by
    simp_rw [hSqEq]
    exact hTwo
  refine ⟨hfinite, ?_, hUpper⟩
  change (1 / 2 - c) * (∫ y, f y ∂U) ≤ U.real s
  calc
    _ = (∫ y, f y ∂U) / 2 - c * (∫ y, f y ∂U) := by ring
    _ ≤ (∫ y, f y * f y ∂U) - c * (∫ y, f y ∂U) :=
      sub_le_sub_right hTwo' _
    _ ≤ U.real s := sub_le_iff_le_add.mpr hLower


