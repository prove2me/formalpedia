-- Prove2me | solution 1 for RefractedLevy2010.Bridges.zeroThresholdJumpHazard
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:10:04.012053+00:00
-- url     : https://prove2.me/submissions/f1a2a039-4830-4491-a740-5bf14b8b7abb

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_dd.hex_df.Thm_RefractedLevy2010_Bridges_jumpTailLIntegralToReal
import Theorems.hex_6a.hex_63.Thm_RefractedLevy2010_Bridges_negativeTailHazardLocalContinuity
import Theorems.hex_b7.hex_0b.Thm_RefractedLevy2010_Bridges_negativeTailExponentDifference
import Theorems.hex_9f.hex_a0.Thm_RefractedLevy2010_Bridges_negativeTailHazardIdentification
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (Y : SpectrallyNegativeLevy P 𝓕)
    (hY : ¬(Y.BoundedVariation ∧ Y.drift≤0)) (q r B x : ℝ) (hq : 0≤q) (hr : 0<r)
    (hx : 0<x) (hR : Y.ψ r=q) (hRay : ∀ θ>B,q<Y.ψ θ) (V D : ℝ → ℝ) (hV : IsScaleFunction Y q V)
    (hLip : ∀ a b,0<a → a≤b → ∃ K : ℝ≥0,LipschitzOnWith K V (Icc a b))
    (hC : ContinuousOn (fun y=>(Y.σ^2/2)*deriv V y) (Ioi 0)) (h0 : (Y.σ^2/2)*V 0=0)
    (hD0 : ∀ y<0,D y=0) (hnD : ∀ᵐ y ∂(volume : Measure ℝ),0≤D y)
    (hD : ∀ y>0,D y=Real.exp (-r*y)*V x-V (x-y)) :
    Z V q x-q/r*V x -
      (∫⁻ y,ENNReal.ofReal (D y)*Y.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      (Y.σ^2/2)*(deriv V x-r*V x) := by
  let A (y : ℝ) := (Y.ν (Iio (-y))).toReal
  have hν : IsLevyMeasure Y.ν :=
    ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl)) Y.ν_Ici,Y.ν_integrable⟩
  letI := IsLevyMeasure.sigmaFinite hν
  have hmA : Measurable A := by
    let Q := {p : ℝ × ℝ | p.2 < -p.1}.indicator (fun _ => (1:ℝ≥0∞))
    have hQ : Measurable Q := measurable_const.indicator (measurableSet_lt measurable_snd measurable_fst.neg)
    have he (y : ℝ) : (∫⁻ z,Q (y,z) ∂Y.ν)=Y.ν (Iio (-y)) := by
      change (∫⁻ z,(Iio (-y)).indicator (fun _ => (1:ℝ≥0∞)) z ∂Y.ν)=_
      rw [lintegral_indicator measurableSet_Iio,setLIntegral_const,one_mul]
    dsimp only [A]
    simp_rw [← he]
    exact hQ.lintegral_prod_right'.ennreal_toReal
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  obtain ⟨hI,_⟩ := Bridges.negativeTailHazardLocalContinuity V A r hr hVm hmA hVn
    (fun _=>ENNReal.toReal_nonneg) hV.1 hVmon (hV.2.2.1.mono Ioi_subset_Ici_self) hLip
    (Bridges.negativeTailExponentDifference Y r (r+1) hr (by linarith)).1
  have hAe : (fun y=>(Real.exp (-r*y)*V x-V (x-y))*A y) =ᵐ[volume.restrict (Ioi 0)]
      fun y=>D y*A y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    rw [hD y hy]
  rw [Bridges.jumpTailLIntegralToReal Y.ν hν D hD0 hnD ((hI x hx).congr hAe),
    ← integral_congr_ae hAe]
  have H := Bridges.negativeTailHazardIdentification Y hY q r B hq hr hRay V hV hLip hC h0 x hx
  change (∫ y in Ioi (0:ℝ),(Real.exp (-r*y)*V x-V (x-y))*A y)=_ at H
  rw [H,hR]
  ring
