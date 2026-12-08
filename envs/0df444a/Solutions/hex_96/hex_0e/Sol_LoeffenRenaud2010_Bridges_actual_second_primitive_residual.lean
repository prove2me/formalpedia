-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_second_primitive_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:49:22.807485+00:00
-- url     : https://prove2.me/submissions/750c6aec-af80-4932-8c6e-cc66734e91ff

import Theorems.hex_77.hex_95.Thm_LoeffenRenaud2010_Bridges_scale_second_primitive_jump_fubini
import Theorems.hex_01.hex_2b.Thm_LoeffenRenaud2010_Bridges_scale_primitive_continuous_derivative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC : ContDiffOn ℝ 1 W (Ioi 0)) (hσ0 : X.σ^2*W 0 = 0)
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))] :
    let I := LoeffenRenaud2010.integratedScale W
    let J := fun t => ∫ s in (0 : ℝ)..t, I s
    (∀ t > 0, X.generator I t-q*I t = 1) →
    ∀ x > 0, X.GeneratorIntegrable J x → X.generator J x-q*J x = x := by
  let I := LoeffenRenaud2010.integratedScale W
  let J := fun t => ∫ s in (0 : ℝ)..t, I s
  change (∀ t > 0, X.generator I t-q*I t = 1) →
    ∀ x > 0, X.GeneratorIntegrable J x → X.generator J x-q*J x = x
  intro hRes x hx hJi
  let c := (Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)
  let A := X.σ^2/2
  let K := fun t => ∫ y in Iio (0 : ℝ), I (t+y)-I t-(y*c y)*W t ∂X.ν
  have hWM : Monotone W := by
    intro u v huv
    by_cases hu : 0 ≤ u
    · exact hW.2.2.2.1 hu (hu.trans huv) huv
    · rw [hW.1 u (lt_of_not_ge hu)]
      by_cases hv : 0 ≤ v
      · exact hW.2.1 v hv
      · rw [hW.1 v (lt_of_not_ge hv)]
  have hW0 (u : ℝ) : 0 ≤ W u := by
    by_cases hu : 0 ≤ u
    · exact hW.2.1 u hu
    · rw [hW.1 u (lt_of_not_ge hu)]
  have hI := (LoeffenRenaud2010.Bridges.scale_primitive_continuous_derivative W hW.2.2.1).2
  have hIcon : Continuous I :=
    intervalIntegral.continuous_primitive (fun _ _ => hWM.intervalIntegrable) 0
  have hJ (t : ℝ) : HasDerivAt J (I t) t :=
    intervalIntegral.integral_hasDerivAt_right (hIcon.intervalIntegrable 0 t)
      hIcon.stronglyMeasurable.stronglyMeasurableAtFilter hIcon.continuousAt
  have hD (t : ℝ) (ht : 0 < t) : iteratedDeriv 2 I t = deriv W t := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with z hz
    exact (hI z hz).deriv
  have hD2 : iteratedDeriv 2 J x = W x := by
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one]
    rw [show deriv J = I from funext (fun z => (hJ z).deriv)]
    exact (hI x hx).deriv
  have heJ (y : ℝ) : SpectrallyNegativeLevy.generatorIntegrand J x y =
      J (x+y)-J x-(y*c y)*I x := by
    unfold SpectrallyNegativeLevy.generatorIntegrand c
    rw [(hJ x).deriv]
    ring
  have hF := LoeffenRenaud2010.Bridges.scale_second_primitive_jump_fubini X.ν
    W hWM hW0 hW.1 (fun _ _ => hWM.intervalIntegrable) x hx.le
  have hF' : (∫ t in (0 : ℝ)..x, K t) =
       ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand J x y ∂X.ν := by
    simp only [heJ]
    exact hF (hJi.congr_fun (fun y _ => heJ y) measurableSet_Iio)
  have heI (t : ℝ) (ht : 0 < t) : K t = 1 - A*deriv W t-X.c*W t+q*I t := by
    have H := hRes t ht
    unfold SpectrallyNegativeLevy.generator at H
    rw [hD t ht,(hI t ht).deriv] at H
    have he : (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand I t y ∂X.ν) = K t := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro y _
      unfold SpectrallyNegativeLevy.generatorIntegrand c
      rw [(hI t ht).deriv]
      ring
    rw [he] at H
    change A*deriv W t+X.c*W t+K t-q*I t = 1 at H
    linarith
  have hWder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) x) : HasDerivAt W (deriv W t) t :=
    (((hC.differentiableOn (by norm_num)) t ht.1).differentiableAt (Ioi_mem_nhds ht.1)).hasDerivAt
  have hCW : ContinuousOn W (Icc (0 : ℝ) x) := hW.2.2.1.mono Icc_subset_Ici_self
  have hWi : IntervalIntegrable (deriv W) volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg hCW hWder (fun t _ => hWM.deriv_nonneg)
  have hIntW : (∫ t in (0 : ℝ)..x, deriv W t) = W x-W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hCW hWder hWi
  have hA : IntervalIntegrable (fun t => A*deriv W t) volume 0 x := hWi.const_mul A
  have hC' : IntervalIntegrable (fun t => X.c*W t) volume 0 x := hWM.intervalIntegrable.const_mul X.c
  have hQ : IntervalIntegrable (fun t => q*I t) volume 0 x := (hIcon.intervalIntegrable _ _).const_mul q
  have hOne : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 x := intervalIntegrable_const
  have hEq : (∫ t in (0 : ℝ)..x, K t) = x - A*(W x-W 0)-X.c*I x+q*J x := by
    calc
      _ = ∫ t in (0 : ℝ)..x, (1-A*deriv W t-X.c*W t)+q*I t := by
        apply intervalIntegral.integral_congr_ae'
        · exact Eventually.of_forall (fun t ht => heI t ht.1)
        · exact Eventually.of_forall (fun _ ht => (not_lt_of_ge hx.le (ht.1.trans_le ht.2)).elim)
      _ = _ := by
        have h1 := intervalIntegral.integral_sub hOne hA
        have h2 := intervalIntegral.integral_sub (hOne.sub hA) hC'
        have h3 := intervalIntegral.integral_add ((hOne.sub hA).sub hC') hQ
        rw [h3,h2,h1,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,hIntW]
        simp [I,J,LoeffenRenaud2010.integratedScale,intervalIntegral.integral_const]
  have hAw : A*W 0 = 0 := by
    unfold A
    linear_combination hσ0/2
  change X.generator J x-q*J x=x
  rw [SpectrallyNegativeLevy.generator,hD2,(hJ x).deriv,← hF',hEq]
  change A*W x+X.c*I x+(x-A*(W x-W 0)-X.c*I x+q*J x)-q*J x=x
  linear_combination hAw
