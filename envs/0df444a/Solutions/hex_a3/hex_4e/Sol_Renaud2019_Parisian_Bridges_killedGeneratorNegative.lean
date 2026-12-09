-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.killedGeneratorNegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:52:00.514497+00:00
-- url     : https://prove2.me/submissions/30001995-873a-4d55-923a-6b08ad93a745

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Ring
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (f : ℝ → ℝ) (p q θ k : ℝ)
    (hψ : L.ψ θ = p + q)
    (hneg : ∀ y < 0, f y = k * Real.exp (θ * y))
    (x : ℝ) (hx : x < 0) : killedGenerator L p q f x = 0 := by
  let g : ℝ → ℝ := fun y => k * Real.exp (θ * y)
  have he (y : ℝ) (hy : y < 0) : f =ᶠ[𝓝 y] g := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact hneg z hz
  have hd : deriv f x = deriv g x := (he x hx).deriv_eq
  have hdd : iteratedDeriv 2 f x = iteratedDeriv 2 g x := by
    have he' : deriv f =ᶠ[𝓝 x] deriv g := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact (he y hy).deriv_eq
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
      iteratedDeriv_zero] using he'.deriv_eq
  have hj :
      (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂L.ν) =
      ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand g x y ∂L.ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
    simp only [mem_Iio] at hy
    simp only [SpectrallyNegativeLevy.generatorIntegrand, hd,
      show f x = g x from hneg x hx, show f (x+y) = g (x+y) from
        hneg (x+y) (add_neg hx hy)]
  have heq : L.generator f x = L.generator g x := by
    unfold SpectrallyNegativeLevy.generator
    rw [hd, hdd, hj]
  rw [killedGenerator, if_neg (ne_of_lt hx), if_pos hx, heq, hneg x hx]
  change L.generator (fun y => k * Real.exp (θ * y)) x - (q+p)*(k*Real.exp (θ*x)) = 0
  rw [levy_generator_const_mul, generator_exp_eq_psi, hψ]
  ring
