-- Prove2me | solution 1 for AvramDividend.Classical.generator_boundary_left_order_of_matching_jets
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-19T12:47:48.306581+00:00
-- url     : https://prove2.me/submissions/24dfd93a-54f5-40e0-809b-4e56f25f896d

import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (f g : ℝ → ℝ) (a : ℝ)
    (hle : ∀ z : ℝ, z ≤ a → f z ≤ g z)
    (hat : f a = g a)
    (hder : deriv f a = deriv g a)
    (hsecond : iteratedDeriv 2 f a = iteratedDeriv 2 g a)
    (hf : X.GeneratorIntegrable f a)
    (hg : X.GeneratorIntegrable g a) :
    X.generator f a ≤ X.generator g a := by
  have hjump : ∀ y ∈ Iio (0 : ℝ),
      SpectrallyNegativeLevy.generatorIntegrand f a y ≤
        SpectrallyNegativeLevy.generatorIntegrand g a y := by
    intro y hy
    have hxy : a + y ≤ a := by have := (show y < 0 from hy); linarith
    have hfg : f (a + y) ≤ g (a + y) := hle _ hxy
    unfold SpectrallyNegativeLevy.generatorIntegrand
    rw [hat, hder]
    linarith
  have hjumpint : (∫ y in Iio (0 : ℝ),
      SpectrallyNegativeLevy.generatorIntegrand f a y ∂X.ν) ≤
        ∫ y in Iio (0 : ℝ),
          SpectrallyNegativeLevy.generatorIntegrand g a y ∂X.ν := by
    exact setIntegral_mono_on hf hg measurableSet_Iio hjump
  unfold SpectrallyNegativeLevy.generator
  rw [hsecond, hder]
  linarith
