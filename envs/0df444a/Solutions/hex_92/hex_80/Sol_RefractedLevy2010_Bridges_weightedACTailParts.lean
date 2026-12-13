-- Prove2me | solution 1 for RefractedLevy2010.Bridges.weightedACTailParts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:10.015057+00:00
-- url     : https://prove2.me/submissions/477b910d-d210-4d56-b2d3-b8ee735d8ef2

import Mathlib
import Theorems.hex_88.hex_66.Thm_RefractedLevy2010_Bridges_integrableTailLimitZero

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (H : ℝ → ℝ) (r b : ℝ)
    (hAC : ∀ t≥b, AbsolutelyContinuousOnInterval H b t)
    (hH : IntegrableOn (fun z => Real.exp (-r*z)*H z) (Ioi b))
    (hD : IntegrableOn (fun z => Real.exp (-r*z)*deriv H z) (Ioi b)) :
    (∫ z in Ioi b,Real.exp (-r*z)*deriv H z)
      = r*(∫ z in Ioi b,Real.exp (-r*z)*H z)-Real.exp (-r*b)*H b := by
  let E (z : ℝ) := Real.exp (-r*z)
  let A (z : ℝ) := E z*H z
  let B (z : ℝ) := E z*deriv H z
  have e (t : ℝ) (ht : b≤t) : (∫ z in b..t,B z) =
      A t-A b+r*(∫ z in b..t,A z) := by
    have hE : AbsolutelyContinuousOnInterval E b t := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
    have hEd (z : ℝ) : deriv E z= -r*E z := by
      have H := (((hasDerivAt_id z).const_mul (-r)).exp).deriv
      simpa only [id_eq,mul_one,mul_comm,E] using H
    have Hpart := hE.integral_mul_deriv_eq_deriv_mul (hAC t ht)
    simp_rw [hEd,show ∀ z,-r*E z*H z=(-r)*A z by intro; dsimp [A]; ring,
      intervalIntegral.integral_const_mul] at Hpart
    linarith [Hpart]
  have hAl : Tendsto (fun t=>∫ z in b..t,A z) atTop (𝓝 (∫ z in Ioi b,A z)) :=
    intervalIntegral_tendsto_integral_Ioi b hH tendsto_id
  have hBl : Tendsto (fun t=>∫ z in b..t,B z) atTop (𝓝 (∫ z in Ioi b,B z)) :=
    intervalIntegral_tendsto_integral_Ioi b hD tendsto_id
  let L := (∫ z in Ioi b,B z)+A b-r*(∫ z in Ioi b,A z)
  have hLim : Tendsto A atTop (𝓝 L) := by
    refine ((hBl.add_const (A b)).sub (hAl.const_mul r)).congr' ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    linarith only [e t ht]
  have hz := RefractedLevy2010.Bridges.integrableTailLimitZero A b L hH hLim
  have E' : (∫ z in Ioi b,B z)=r*(∫ z in Ioi b,A z)-A b := by
    change (∫ z in Ioi b,B z)+A b-r*(∫ z in Ioi b,A z)=0 at hz
    linarith
  exact E'
