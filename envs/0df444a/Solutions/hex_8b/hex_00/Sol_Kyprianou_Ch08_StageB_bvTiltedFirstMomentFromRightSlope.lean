-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvTiltedFirstMomentFromRightSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:37:08.031918+00:00
-- url     : https://prove2.me/submissions/76eb0039-a5d3-4f15-9b85-a196aa6da128

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped ENNReal Topology
set_option autoImplicit false

/-- A finite right slope of a bounded-variation Laplace exponent
    identifies the exact tilted negative first moment, also at tilt zero. -/
theorem solution (ν : Measure ℝ) (ψ : ℝ → ℝ) (d c s : ℝ) (hc : 0 ≤ c)
    (hG : ∀ b : ℝ, 0 ≤ b →
      IntegrableOn (fun z : ℝ => 1-Real.exp (b*z)) (Iio 0) ν ∧
        ψ b = d*b - ∫ z in Iio (0 : ℝ), 1-Real.exp (b*z) ∂ν)
    (hS : Tendsto (fun h : ℝ => (ψ (c+h)-ψ c)/h) (𝓝[>] 0) (𝓝 s)) :
    0 ≤ d-s ∧
    (∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c*z)) * ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (d-s) := by
  let μ := ν.restrict (Iio (0 : ℝ))
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ)+1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hAnti : Antitone a := by
    intro i j hij
    dsimp [a]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have h0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h0' : Tendsto a atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨h0,Eventually.of_forall ha⟩
  let F : ℕ → ℝ → ℝ := fun n z => Real.exp (c*z)*((1-Real.exp (a n*z))/a n)
  let G : ℝ → ℝ := fun z => Real.exp (c*z)*(-z)
  let J : ℝ → ℝ → ℝ := fun b z => 1-Real.exp (b*z)
  have hF (n : ℕ) : F n = fun z => (J (c+a n) z - J c z)/a n := by
    funext z
    dsimp [F,J]
    rw [add_mul,Real.exp_add]
    ring
  have hFi (n : ℕ) : Integrable (F n) μ := by
    rw [hF]
    exact ((hG (c+a n) (add_nonneg hc (ha n).le)).1.sub (hG c hc).1).div_const (a n)
  have hFN (n : ℕ) : ∀ᵐ z ∂μ, 0 ≤ F n z := by
    filter_upwards [self_mem_ae_restrict (μ := ν) (measurableSet_Iio (a := (0 : ℝ)))] with z hz
    have hz' : z ≤ 0 := (show z < 0 from hz).le
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (sub_nonneg.mpr
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (ha n).le hz'))) (ha n).le)
  have hRI (n : ℕ) : (∫ z, F n z ∂μ) = d-(ψ (c+a n)-ψ c)/a n := by
    rw [hF,integral_div]
    rw [integral_sub (hG (c+a n) (add_nonneg hc (ha n).le)).1 (hG c hc).1]
    have hA : (∫ z, J (c+a n) z ∂μ) = d*(c+a n)-ψ (c+a n) := by
      have h := (hG (c+a n) (add_nonneg hc (ha n).le)).2
      change ψ (c+a n) = d*(c+a n)-∫ z, J (c+a n) z ∂μ at h
      linarith
    have hC : (∫ z, J c z ∂μ) = d*c-ψ c := by
      have h := (hG c hc).2
      change ψ c = d*c-∫ z, J c z ∂μ at h
      linarith
    rw [hA,hC]
    field_simp [(ha n).ne']
    ring
  have hInt (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂μ) =
      ENNReal.ofReal (d-(ψ (c+a n)-ψ c)/a n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (hFN n),hRI]
  have hMono (z : ℝ) : Monotone fun n => ENNReal.ofReal (F n z) := by
    intro i j hij
    have hCv : ConvexOn ℝ univ (fun h : ℝ => Real.exp (h*z)) := by
      simpa [Function.comp_def,mul_comm] using
        convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ z)
    have hs := hCv.secant_mono (mem_univ (0 : ℝ)) (mem_univ (a j)) (mem_univ (a i))
      (ha j).ne' (ha i).ne' (hAnti hij)
    simp only [zero_mul,Real.exp_zero,sub_zero] at hs
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    have hh := neg_le_neg hs
    simpa only [← neg_div, neg_sub] using hh
  have hLim (z : ℝ) : Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
      (𝓝 (ENNReal.ofReal (G z))) := by
    have hDer : HasDerivAt (fun h : ℝ => Real.exp (h*z)) z 0 := by
      simpa only [zero_mul,Real.exp_zero,one_mul,Function.comp_def,id_eq] using
        (Real.hasDerivAt_exp (0*z)).comp 0 ((hasDerivAt_id (0 : ℝ)).mul_const z)
    have hSec : Tendsto (fun t : ℝ => (Real.exp (t*z)-1)/t) (𝓝[>] 0) (𝓝 z) := by
      simpa only [zero_add,zero_mul,Real.exp_zero,smul_eq_mul,div_eq_inv_mul] using
        hDer.tendsto_slope_zero_right
    have hg : Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
      have hK : Tendsto (fun _ : ℕ => Real.exp (c*z)) atTop (𝓝 (Real.exp (c*z))) :=
        tendsto_const_nhds
      have ht := hK.mul (hSec.comp h0').neg
      simpa only [F,G,Function.comp_def,← neg_div,neg_sub] using ht
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
  have hMeas (n : ℕ) : AEMeasurable (fun z => ENNReal.ofReal (F n z)) μ := by
    have hm : Measurable (F n) := by dsimp only [F]; fun_prop
    exact hm.ennreal_ofReal.aemeasurable
  have hA := lintegral_tendsto_of_tendsto_of_monotone hMeas
    (Eventually.of_forall hMono) (Eventually.of_forall hLim)
  have hD : Tendsto (fun _ : ℕ => d) atTop (𝓝 d) := tendsto_const_nhds
  have hDS : Tendsto (fun n => d-(ψ (c+a n)-ψ c)/a n) atTop (𝓝 (d-s)) :=
    hD.sub (hS.comp h0')
  have hB : Tendsto (fun n => ENNReal.ofReal (d-(ψ (c+a n)-ψ c)/a n)) atTop
      (𝓝 (ENNReal.ofReal (d-s))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDS
  have hEq := tendsto_nhds_unique (hA.congr hInt) hB
  refine ⟨?_,?_⟩
  · apply ge_of_tendsto' hDS
    intro n
    rw [← hRI n]
    exact integral_nonneg_of_ae (hFN n)
  · simpa only [G,ENNReal.ofReal_mul (Real.exp_nonneg _)] using hEq
