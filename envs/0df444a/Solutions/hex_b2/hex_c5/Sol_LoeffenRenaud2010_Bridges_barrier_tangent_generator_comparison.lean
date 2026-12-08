-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_tangent_generator_comparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:20:32.159343+00:00
-- url     : https://prove2.me/submissions/4c088042-32e2-4dea-857e-c7f8da30fd40

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (f g : ℝ → ℝ) (q x : ℝ)
    (hq : 0 ≤ q) (hvalue : g x ≤ f x) (hgrad : deriv f x = deriv g x)
    (hcurv : X.σ ^ 2 / 2 * iteratedDeriv 2 f x ≤ X.σ ^ 2 / 2 * iteratedDeriv 2 g x)
    (hjump : ∀ y < (0 : ℝ), f (x+y) - g (x+y) ≤ f x - g x)
    (hf : X.GeneratorIntegrable f x) (hg : X.GeneratorIntegrable g x) :
    X.generator f x - q*f x ≤ X.generator g x - q*g x := by
  have hi : ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂X.ν ≤
      ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g x y ∂X.ν := by
    refine integral_mono_ae hf hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hgrad]
    linarith [hjump y hy]
  unfold SpectrallyNegativeLevy.generator
  rw [hgrad]
  linarith [mul_le_mul_of_nonneg_left hvalue hq]
