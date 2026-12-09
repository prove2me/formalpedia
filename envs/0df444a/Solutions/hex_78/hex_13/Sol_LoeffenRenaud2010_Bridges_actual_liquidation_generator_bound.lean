-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_liquidation_generator_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:06:09.85203+00:00
-- url     : https://prove2.me/submissions/c25bd2d5-444b-4380-a2d0-d531fd25c7b1

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hσ : X.σ = 0)
    (hν : IntegrableOn (fun y : ℝ => y) (Iio 0) X.ν)
    (q S K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) (hK1 : K ≤ 1) (x : ℝ) (hx : 0 < x)
    (hbound : X.drift ≤ K*(∫ y in Iio (0 : ℝ), -y ∂X.ν) + S*q) :
    let f := fun u : ℝ => if 0 ≤ u then u+S else S+K*u
    X.GeneratorIntegrable f x ∧ deriv f x = 1 ∧ X.generator f x ≤ q*f x := by
  intro f
  have hfx : f x = x + S := by simp [f, hx.le]
  have hderiv : deriv f x = 1 := by
    have heq : f =ᶠ[nhds x] fun u => u + S := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      simp [f, le_of_lt (show (0:ℝ) < u from hu)]
    rw [heq.deriv_eq]
    simp
  have hfm : Measurable f := by
    refine Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
  -- φ(y) = f(x+y) - f(x) - K y
  let φ : ℝ → ℝ := fun y => f (x+y) - f x - K*y
  let ind : ℝ → ℝ := fun y => y * (Ioo (-1:ℝ) 1).indicator 1 y
  have hh : ∀ y, SpectrallyNegativeLevy.generatorIntegrand f x y = φ y + K*y - ind y := by
    intro y; simp only [SpectrallyNegativeLevy.generatorIntegrand, hderiv, φ, ind]; ring
  have hindm : Measurable ind := by
    simp only [ind]
    exact measurable_id.mul ((measurable_const).indicator measurableSet_Ioo)
  have hind : IntegrableOn ind (Iio 0) X.ν := by
    refine Integrable.mono' hν.norm hindm.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [ind, norm_mul, Real.norm_eq_abs]
    by_cases h : y ∈ Ioo (-1:ℝ) 1 <;> simp [h]
  have hφbound : ∀ y < 0, |φ y| ≤ 2*|y| := by
    intro y hy
    simp only [φ, f, hx.le, if_true]
    by_cases h : 0 ≤ x + y
    · simp only [h, if_true]
      rw [abs_le, abs_of_neg hy]; constructor <;> nlinarith
    · simp only [h, if_false]
      rw [abs_le, abs_of_neg hy]; constructor <;> nlinarith
  have hφ : IntegrableOn φ (Iio 0) X.ν := by
    refine Integrable.mono' (hν.norm.const_mul 2) ?_ ?_
    · exact ((hfm.comp (measurable_const.add measurable_id)).sub measurable_const |>.sub
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      simpa [Real.norm_eq_abs] using hφbound y hy
  have hKy : IntegrableOn (fun y => K*y) (Iio 0) X.ν := hν.const_mul K
  have hint : X.GeneratorIntegrable f x := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable
    have : SpectrallyNegativeLevy.generatorIntegrand f x = fun y => φ y + K*y - ind y :=
      funext hh
    rw [this]
    exact (hφ.add hKy).sub hind
  refine ⟨hint, hderiv, ?_⟩
  have hφle : ∫ y in Iio (0:ℝ), φ y ∂X.ν ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Iio
    intro y hy
    have hy : y < 0 := hy
    simp only [φ, f, hx.le, if_true]
    by_cases h : 0 ≤ x + y
    · simp only [h, if_true]; nlinarith
    · simp only [h, if_false]; nlinarith
  have hI : ∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂X.ν =
      (∫ y in Iio (0:ℝ), φ y ∂X.ν) + K * (∫ y in Iio (0:ℝ), y ∂X.ν) -
        ∫ y in Ioo (-1:ℝ) 0, y ∂X.ν := by
    simp_rw [hh]
    rw [integral_sub (show Integrable (fun y => φ y + K*y) (X.ν.restrict (Iio 0)) from hφ.add hKy) hind,
      integral_add hφ hKy, integral_const_mul]
    congr 1
    have : ind = (Ioo (-1:ℝ) 1).indicator (fun y => y) := by
      ext y; by_cases h : y ∈ Ioo (-1:ℝ) 1 <;> simp [ind, h]
    rw [this, setIntegral_indicator measurableSet_Ioo]
    congr 2
    ext y; simp only [mem_inter_iff, mem_Iio, mem_Ioo]; constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
  have hneg : ∫ y in Iio (0 : ℝ), -y ∂X.ν = -∫ y in Iio (0 : ℝ), y ∂X.ν := integral_neg _
  simp only [SpectrallyNegativeLevy.generator, hσ, hderiv, hI, hfx]
  simp only [SpectrallyNegativeLevy.drift, hneg] at hbound
  nlinarith
