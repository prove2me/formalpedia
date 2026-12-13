-- Prove2me | solution 1 for KLP2012.Bridges.compactRateHJBProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:29:31.307942+00:00
-- url     : https://prove2.me/submissions/52185847-542d-405c-9da6-b78293e58fe4

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_b7.hex_2b.Thm_KLP2012_Bridges_generatorOnLeftAgreement
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q δ R a M : ℝ) (ha : 0<a) (hR : 0<R)
    (g : ℝ → ℝ) (hG : ContDiff ℝ 2 g)
    (h0 : ∀ x≤-a,g x=0) (hM : ∀ x,0≤g x ∧ g x≤M)
    (hH : ∀ x≥0,∀ r∈Icc (0:ℝ) δ,discountedGenerator X q g x-r*deriv g x+r≤0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ HasCompactSupport f ∧
      (∀ x≤-a,f x=0) ∧ (∀ x,0≤f x ∧ f x≤M) ∧
      (∀ x≤R+1,f x=g x) ∧
      (∀ x∈Icc (0:ℝ) R,∀ r∈Icc (0:ℝ) δ,discountedGenerator X q f x-r*deriv f x+r≤0) := by
  let S := max (a+1) (R+1)
  have hS : 0 < S := by dsimp [S]; positivity
  let χ : ContDiffBump (0:ℝ) := ⟨S,S+1,hS,lt_add_one _⟩
  let f (x : ℝ) := χ x*g x
  have hfC : ContDiff ℝ 2 f := χ.contDiff.mul hG
  have hr (x : ℝ) (hx : x≤R+1) : f x=g x := by
    by_cases H : x≤-a
    · simp [f,h0 x H]
    · have hm : x∈Metric.closedBall (0:ℝ) χ.rIn := by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]
        exact ⟨by linarith [le_max_left (a+1) (R+1)],hx.trans (le_max_right _ _)⟩
      simp [f,χ.one_of_mem_closedBall hm]
  have hFC : HasCompactSupport f := by
    change HasCompactSupport ((χ : ℝ → ℝ) * g)
    exact χ.hasCompactSupport.mul_right
  refine ⟨f,hfC,hFC,fun x hx=>by simp [f,h0 x hx],fun x=>?_,hr,?_⟩
  · exact ⟨mul_nonneg χ.nonneg (hM x).1,
      (mul_le_mul_of_nonneg_right χ.le_one (hM x).1).trans (by simpa using (hM x).2)⟩
  · intro x hx r hr'
    have e : f =ᶠ[𝓝 x] g := by
      filter_upwards [Iio_mem_nhds (by linarith [hx.2] : x<R+1)] with z hz
      exact hr z (mem_Iio.mp hz).le
    have he : deriv f x=deriv g x := e.deriv_eq
    have h2 : iteratedDeriv 2 f x=iteratedDeriv 2 g x := e.iteratedDeriv_eq 2
    have hJ : (∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂X.ν)=
        ∫ y in Iio (0:ℝ),SpectrallyNegativeLevy.generatorIntegrand g x y ∂X.ν := by
      apply setIntegral_congr_fun measurableSet_Iio
      intro y hy
      unfold SpectrallyNegativeLevy.generatorIntegrand
      rw [he,e.eq_of_nhds,hr (x+y) (by linarith [hx.2,mem_Iio.mp hy])]
    have he' : discountedGenerator X q f x=discountedGenerator X q g x := by
      unfold discountedGenerator SpectrallyNegativeLevy.generator
      rw [he,e.eq_of_nhds,h2,hJ]
    rw [he',he]
    exact hH x hx.1 r hr'
