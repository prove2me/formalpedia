-- Prove2me | solution 1 for Noba2021.Bridges.smallJumpLawVarianceBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:58:22.321365+00:00
-- url     : https://prove2.me/submissions/7dc34d55-f1a7-4e6e-ad8d-db708a135743

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Theorems.hex_1e.hex_00.Thm_Noba2021_Bridges_compensatedSmallExponentQuadratic
import Theorems.hex_b7.hex_d1.Thm_Noba2021_Bridges_secondMomentFromCharFunQuadratic
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (ν N : Measure ℝ) [IsProbabilityMeasure N]
    (hν : Integrable (fun z : ℝ => z^2) ν) (hN : Integrable (fun z : ℝ => z^2) N)
    (hS : ∀ᵐ z ∂ν, |z|<1) (t : ℝ) (ht : 0≤t)
    (h : ∀ ξ : ℝ, charFun N ξ =
      Complex.exp ((t:ℂ)*(∫ z, levyCompensatedIntegrand ξ z ∂ν))) :
    (∫ z, z^2 ∂N) ≤ 4*t*(∫ z, z^2 ∂ν) := by
  let V := ∫ z, z^2 ∂ν
  have hV : 0≤V := integral_nonneg (fun z => sq_nonneg z)
  have he (ξ : ℝ) : |ξ|≤1 →
      ‖(t:ℂ)*(∫ z, levyCompensatedIntegrand ξ z ∂ν)‖ ≤ t*ξ^2*V := by
    intro K
    have H := Noba2021.Bridges.compensatedSmallExponentQuadratic ν hν (hS.mono fun _ h => h.le)
      t ht ξ K
    have hInt : (∫ z, levyCompensatedIntegrand ξ z ∂ν) =
        ∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1-((↑(ξ*z):ℂ)*Complex.I) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hS] with z hz
      unfold levyCompensatedIntegrand
      rw [if_pos hz]
      have he : (z:ℂ)*(ξ:ℂ)*Complex.I = (↑(ξ*z):ℂ)*Complex.I := by push_cast; ring
      rw [he,mul_one]
    rw [hInt]
    exact H
  have B : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ), ‖1-charFun N ξ‖ ≤ (2*t*V)*ξ^2 := by
    have h₁ : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ), |ξ|≤1 := by
      have hh := (continuous_abs.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const
        (by simp : |(0:ℝ)| < 1)
      exact (hh.mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
    have hF : Continuous (fun ξ : ℝ => t*ξ^2*V) := by fun_prop
    have h₂ : ∀ᶠ ξ : ℝ in 𝓝[≠] (0:ℝ), t*ξ^2*V≤1 := by
      have hh := (hF.continuousAt (x:=(0:ℝ))).eventually_lt continuousAt_const
        (by simp : t*(0:ℝ)^2*V < 1)
      exact (hh.mono fun _ h => h.le).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁,h₂] with ξ h₁ h₂
    have H := he ξ h₁
    rw [h,norm_sub_rev]
    exact (Complex.norm_exp_sub_one_le (H.trans h₂)).trans
      ((mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by ring))
  have H := Noba2021.Bridges.secondMomentFromCharFunQuadratic N hN (2*t*V) B
  change _ ≤ 4*t*V
  linarith
