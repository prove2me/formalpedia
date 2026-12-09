-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_generator_subtract_affine
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T16:04:19.585629+00:00
-- url     : https://prove2.me/submissions/e84b7dd3-0d81-49aa-bf9e-2e3718760d8f

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (v : ℝ → ℝ)
    (S K x : ℝ) (hd : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ v t)
    (hi : X.GeneratorIntegrable v x) :
    let u := fun t => v t-(S+K*t)
    X.GeneratorIntegrable u x ∧ deriv u x = deriv v x-K ∧
      X.generator u x = X.generator v x-K*LoeffenRenaud2010.meanRate X := by
  intro u
  -- derivative of u near x
  have hdu : ∀ᶠ t in 𝓝 x, deriv u t = deriv v t - K := by
    filter_upwards [hd] with t ht
    have h2 : HasDerivAt (fun t => S + K*t) K t := by
      simpa using ((hasDerivAt_id t).const_mul K).const_add S
    exact (ht.hasDerivAt.sub h2).deriv
  have hdx : deriv u x = deriv v x - K := Filter.Eventually.self_of_nhds (p := fun t => deriv u t = deriv v t - K) hdu
  have hdd : iteratedDeriv 2 u x = iteratedDeriv 2 v x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      Filter.EventuallyEq.deriv_eq (f₁ := deriv u) (f := fun t => deriv v t - K) hdu]
    exact deriv_sub_const (f := deriv v) (x := x) K
  -- the correction term
  let g : ℝ → ℝ := fun y => K * y * (Iic (-1 : ℝ)).indicator 1 y
  have hint : IntegrableOn (fun y : ℝ => y) (Iic (-1)) X.ν := by
    have hneg : IntegrableOn (fun y : ℝ => -y) (Iic (-1)) X.ν := by
      refine ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal]
      · simpa [LoeffenRenaud2010.finiteMean] using hm
      · filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
        simp only [Pi.zero_apply]
        have : y ≤ -1 := hy
        linarith
    have := hneg.neg
    exact this.congr_fun (fun y _ => by simp) measurableSet_Iic
  have hgeq : g = (Iic (-1 : ℝ)).indicator (fun y => K * y) := by
    ext y; by_cases hy : y ∈ Iic (-1 : ℝ) <;> simp [g, hy]
  have hgi : IntegrableOn g (Iio 0) X.ν := by
    rw [hgeq]
    exact (IntegrableOn.integrable_indicator (Integrable.const_mul hint K) measurableSet_Iic).integrableOn
  have hpt : ∀ y ∈ Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand u x y =
      SpectrallyNegativeLevy.generatorIntegrand v x y - g y := by
    intro y hy
    have hy0 : y < 0 := hy
    simp only [SpectrallyNegativeLevy.generatorIntegrand, hdx, u, g]
    by_cases h1 : y ∈ Ioo (-1:ℝ) 1
    · have h2 : y ∉ Iic (-1:ℝ) := fun h => by simp at h; exact absurd h1.1 (by simp; linarith)
      simp [h1, h2]; ring
    · have h2 : y ∈ Iic (-1:ℝ) := by
        simp only [mem_Ioo, not_and_or, not_lt] at h1
        rcases h1 with h | h
        · exact h
        · linarith
      simp [h1, h2]; ring
  have hcongr : EqOn (SpectrallyNegativeLevy.generatorIntegrand u x)
      (fun y => SpectrallyNegativeLevy.generatorIntegrand v x y - g y) (Iio 0) := hpt
  have hiu : X.GeneratorIntegrable u x := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable
    exact (hi.sub hgi).congr_fun hcongr.symm measurableSet_Iio
  refine ⟨hiu, hdx, ?_⟩
  have hI : ∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand u x y ∂X.ν =
      (∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand v x y ∂X.ν) -
        ∫ y in Iio (0:ℝ), g y ∂X.ν := by
    rw [setIntegral_congr_fun measurableSet_Iio hcongr, integral_sub hi hgi]
  have hG : ∫ y in Iio (0:ℝ), g y ∂X.ν = K * ∫ y in Iic (-1:ℝ), y ∂X.ν := by
    rw [hgeq, setIntegral_indicator measurableSet_Iic]
    have : Iio (0:ℝ) ∩ Iic (-1) = Iic (-1) := by
      ext y; simp only [mem_inter_iff, mem_Iio, mem_Iic]; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by linarith, h⟩
    rw [this, integral_const_mul]
  simp only [SpectrallyNegativeLevy.generator, LoeffenRenaud2010.meanRate, hdd, hdx, hI, hG]
  ring
