-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hazardPrimitiveRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:05:10.000016+00:00
-- url     : https://prove2.me/submissions/87307c4d-47a2-457d-ab1d-e94ac830078f

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (q a k b : ℝ) (hb : 0≤b)
    (hW : Monotone W) (hC : ContinuousOn W (Ici 0))
    (hAC : ∀ t≥b,AbsolutelyContinuousOnInterval W b t)
    (hkAC : k≠0 → ∀ t≥b,AbsolutelyContinuousOnInterval (deriv W) b t)
    (hkD : k≠0 → ∀ t>0,DifferentiableAt ℝ (deriv W) t) :
    let F (x : ℝ) := Z W q x-a*W x-k*deriv W x
    (∀ t≥b,AbsolutelyContinuousOnInterval F b t) ∧
    (deriv F =ᵐ[(volume : Measure ℝ).restrict (Ioi 0)]
      fun z => q*W z-a*deriv W z-k*iteratedDeriv 2 W z) := by
  intro F
  have hZ (t : ℝ) : AbsolutelyContinuousOnInterval (Z W q) b t := by
    have H : IntervalIntegrable W volume b t := hW.intervalIntegrable
    have hA := H.absolutelyContinuousOnInterval_intervalIntegral (c := b) left_mem_uIcc
    have E : (Z W q) = (fun x => 1+q*(∫ y in (0:ℝ)..b,W y))+fun x => q*(∫ y in b..x,W y) := by
      funext x
      simp only [Pi.add_apply,Z]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hW.intervalIntegrable (a := 0) (b := b))
        (hW.intervalIntegrable (a := b) (b := x))]
      ring
    rw [E]
    have hc₀ : ContDiffOn ℝ 1 (fun _ : ℝ => 1+q*(∫ y in (0:ℝ)..b,W y)) (uIcc b t) :=
      contDiff_const.contDiffOn
    exact hc₀.absolutelyContinuousOnInterval.add (hA.const_mul q)
  constructor
  · intro t ht
    have hK : AbsolutelyContinuousOnInterval (fun x => k*deriv W x) b t := by
      by_cases h : k=0
      · simp only [h,zero_mul]
        exact (show ContDiff ℝ 1 (fun _ : ℝ => (0:ℝ)) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
      · exact (hkAC h t ht).const_mul k
    exact (hZ t |>.sub ((hAC t ht).const_mul a)).sub hK
  · filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ)),
      ae_restrict_of_ae (s := Ioi (0:ℝ)) hW.ae_differentiableAt] with z hz hw
    have hpos : 0<z := hz
    have hc : ContinuousAt W z := hC.continuousAt (Ici_mem_nhds hpos)
    have Hx := intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable (a := 0) (b := z))
      hW.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hc
    have Hd : HasDerivAt (fun x => k*deriv W x) (k*iteratedDeriv 2 W z) z := by
      by_cases h : k=0
      · simpa only [h,zero_mul] using (hasDerivAt_const z (0:ℝ))
      · have K := (hkD h z hpos).hasDerivAt.const_mul k
        simpa only [iteratedDeriv_succ,iteratedDeriv_zero,iteratedDeriv_one] using K
    have hF : HasDerivAt F (q*W z-a*deriv W z-k*iteratedDeriv 2 W z) z :=
      (((Hx.const_mul q).const_add 1).sub (hw.hasDerivAt.const_mul a)).sub Hd
    exact hF.deriv
