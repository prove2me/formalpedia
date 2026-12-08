-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.periodic_profile_below_barrier_and_zero_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:06:04.102454+00:00
-- url     : https://prove2.me/submissions/82e8af62-72b5-4171-bd67-6ee54661fded

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ)
    (hVneg : ∀ y < 0, V y = 0)
    (hConv : ∀ x : ℝ, V x-W x = r*convolution W V 0 x)
    (b x : ℝ) :
    (x ≤ b → profile L q r W V b x = r*W x/(phi L (q+r)*g L q r W b)) ∧
    (b = 0 → profile L q r W V b x =
      r*(V x-r*W 0*Wbar V x)/(phi L (q+r)*(phi L (q+r)-r*W 0)) -
        r*Wdouble V x) := by
  have hw (f : ℝ → ℝ) (hf : ∀ y < 0, f y = 0) : ∀ t ≤ 0, Wbar f t = 0 := by
    intro t ht
    rw [Wbar, intervalIntegral.integral_of_ge ht]
    have hZ : (∫ y in Ioc t 0, f y) = (∫ y in Ioc t 0, (0:ℝ)) := by
      apply setIntegral_congr_ae measurableSet_Ioc
      filter_upwards [(show ∀ᵐ (y:ℝ) ∂volume, y ≠ 0 from ae_iff.mpr (by simp))] with y hy hy'
      exact hf y (lt_of_le_of_ne hy'.2 hy)
    rw [hZ,integral_zero,neg_zero]
  constructor
  · intro hx
    have H := sub_nonpos.mpr hx
    simp [profile,Noba2018.Periodic.convolution,hx,hw V hVneg _ H, Wdouble,
      hw (Wbar V) (fun y hy => hw V hVneg y hy.le) _ H]
  · rintro rfl
    have Z0 : Ztilt L q r W 0 = 1 := by
      simp [Ztilt,AvramDividend.Penalty2015.exponentialScale]
    have H : W x + r*convolution W V 0 x = V x := by linarith [hConv x]
    simp only [profile, sub_zero, H, g, Z0, mul_one]
