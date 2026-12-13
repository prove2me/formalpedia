-- Prove2me | solution 1 for KLP2012.Bridges.generatorOnLeftAgreement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:58:45.891285+00:00
-- url     : https://prove2.me/submissions/0344ba76-47a1-49c9-9b37-c1eb0574fdd2

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (hx : 0<x) (f g : ℝ → ℝ)
    (h : EqOn f g (Iic x))
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hsecond : L.σ=0 ∨
      (DifferentiableAt ℝ (deriv f) x ∧ DifferentiableAt ℝ (deriv g) x)) :
    discountedGenerator L q f x = discountedGenerator L q g x := by
  have hD (y : ℝ) (hy : 0<y) (hyx : y≤x) : deriv f y = deriv g y := by
    have hf' := (hf y hy).differentiableAt (Ioi_mem_nhds hy)
    have hg' := (hg y hy).differentiableAt (Ioi_mem_nhds hy)
    have hE : f =ᶠ[𝓝[Iic y] y] g := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact h (hz.trans hyx)
    rw [←hf'.derivWithin (uniqueDiffWithinAt_Iic y),←hg'.derivWithin (uniqueDiffWithinAt_Iic y)]
    exact hE.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl)
  have hJ : (∫ z in Iio (0:ℝ),SpectrallyNegativeLevy.generatorIntegrand f x z ∂L.ν) =
      ∫ z in Iio (0:ℝ),SpectrallyNegativeLevy.generatorIntegrand g x z ∂L.ν := by
    apply setIntegral_congr_fun measurableSet_Iio
    intro z hz
    simp only [SpectrallyNegativeLevy.generatorIntegrand,hD x hx le_rfl,
      h (show x+z≤x by linarith [mem_Iio.mp hz]),h (mem_Iic.mpr (le_rfl : x≤x))]
  have hSit : L.σ^2/2*iteratedDeriv 2 f x = L.σ^2/2*iteratedDeriv 2 g x := by
    rcases hsecond with H|⟨Hf,Hg⟩
    · simp [H]
    · have hE : deriv f =ᶠ[𝓝[Iic x] x] deriv g := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx)] with y hy1 hy2
        exact hD y hy2 hy1
      congr 1
      simp only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero]
      rw [←Hf.derivWithin (uniqueDiffWithinAt_Iic x),←Hg.derivWithin (uniqueDiffWithinAt_Iic x)]
      exact hE.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl)
  unfold discountedGenerator SpectrallyNegativeLevy.generator
  rw [hSit,hJ,hD x hx le_rfl,h (mem_Iic.mpr (le_rfl : x≤x))]
