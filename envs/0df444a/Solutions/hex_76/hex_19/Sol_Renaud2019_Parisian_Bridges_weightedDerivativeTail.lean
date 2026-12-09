-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.weightedDerivativeTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T23:59:56.415932+00:00
-- url     : https://prove2.me/submissions/288afcd3-f917-4e1d-ad2c-d6da8ef89b80

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V : ℝ → ℝ) (θ : ℝ)
    (hAC : ∀ b ≥ (0 : ℝ), AbsolutelyContinuousOnInterval V 0 b)
    (hmono : Monotone V)
    (hWeight : IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*V y) (Ioi 0))
    (hVan : Tendsto (fun y : ℝ => Real.exp (-θ*y)*V y) atTop (𝓝 0)) :
    IntegrableOn (fun y : ℝ => Real.exp (-θ*y)*deriv V y) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*deriv V y) =
      θ*(∫ y in Ioi (0 : ℝ), Real.exp (-θ*y)*V y)-V 0 := by
  let E (y : ℝ) := Real.exp (-θ*y)
  let F (y : ℝ) := E y*V y
  let G (y : ℝ) := E y*deriv V y
  have hEn (y : ℝ) : 0 ≤ E y := (Real.exp_pos _).le
  have hdp (y : ℝ) : 0 ≤ deriv V y := hmono.deriv_nonneg
  have hGn (y : ℝ) : 0 ≤ G y := mul_nonneg (hEn y) (hdp y)
  have he (y : ℝ) : deriv E y = -θ*E y := by
    have H := (((hasDerivAt_id y).const_mul (-θ)).exp)
    simpa [E, mul_comm, id] using H.deriv
  have hEC : ContDiff ℝ 1 E := by unfold E; fun_prop
  have hGI (b : ℝ) : IntegrableOn G (Ioc 0 b) := by
    by_cases hb : 0 ≤ b
    · exact ((hAC b hb).intervalIntegrable_deriv.continuousOn_mul hEC.continuous.continuousOn).1
    · rw [Ioc_eq_empty (fun h => hb h.le)]
      exact integrableOn_empty
  have hcalc (b : ℝ) (hb : 0 ≤ b) :
      (∫ y in (0 : ℝ)..b, G y) =
        F b - V 0 + θ*(∫ y in (0 : ℝ)..b, F y) := by
    have hEAC : AbsolutelyContinuousOnInterval E 0 b :=
      hEC.contDiffOn.absolutelyContinuousOnInterval
    have H := hEAC.integral_mul_deriv_eq_deriv_mul (hAC b hb)
    change (∫ y in (0 : ℝ)..b, G y) = F b - E 0 * V 0 -
      ∫ y in (0 : ℝ)..b, deriv E y * V y at H
    have hsec : (∫ y in (0 : ℝ)..b, deriv E y * V y) =
        -θ*(∫ y in (0 : ℝ)..b, F y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      change deriv E y*V y = -θ*(E y*V y)
      rw [he, mul_assoc]
    rw [H, hsec, show E 0 = 1 by simp [E]]
    ring
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hWeight tendsto_id
  have hLim : Tendsto (fun b : ℝ => ∫ y in (0 : ℝ)..b, G y) atTop
      (𝓝 (θ*(∫ y in Ioi (0 : ℝ), F y)-V 0)) := by
    have H := (hVan.sub_const (V 0)).add (hlim.const_mul θ)
    have H' : Tendsto (fun b : ℝ => F b - V 0 + θ*(∫ y in (0 : ℝ)..b, F y)) atTop
        (𝓝 (θ*(∫ y in Ioi (0 : ℝ), F y)-V 0)) := by
      have hEq : θ*(∫ y in Ioi (0 : ℝ), F y)-V 0 =
          0 - V 0 + θ*(∫ y in Ioi (0 : ℝ), F y) := by ring
      rw [hEq]
      exact H
    exact H'.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun b hb => (hcalc b hb).symm)
  have hNorm : Tendsto (fun b : ℝ => ∫ y in (0 : ℝ)..b, ‖G y‖) atTop
      (𝓝 (θ*(∫ y in Ioi (0 : ℝ), F y)-V 0)) := by
    simpa only [Real.norm_of_nonneg (hGn _)] using hLim
  have hGI' : IntegrableOn G (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_tendsto _ 0 hGI tendsto_id hNorm
  exact ⟨hGI', tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hGI' tendsto_id) hLim⟩
