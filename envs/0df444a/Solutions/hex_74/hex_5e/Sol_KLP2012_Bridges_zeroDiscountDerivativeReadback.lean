-- Prove2me | solution 1 for KLP2012.Bridges.zeroDiscountDerivativeReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:45:46.557111+00:00
-- url     : https://prove2.me/submissions/0fbbb178-0aa6-470d-b52e-65edbbf97cd0

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_5b.hex_9b.Thm_AvramDividend_Classical_scale_resolvent_convolution_of_continuous_integrable
import Theorems.hex_31.hex_0b.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_standing
import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_62.hex_af.Thm_RefractedLevy2010_Bridges_scaleDerivativePrimitiveExact
import Theorems.hex_1a.hex_1d.Thm_RefractedLevy2010_Bridges_localCausalConvolutionContinuous
import Theorems.hex_47.hex_0e.Thm_KLP2012_Bridges_causalScaleConvolutionDerivative
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W) (hV : IsScaleFunction X 1 V) :
    Tendsto (fun x=>deriv V x-deriv W x) (𝓝[>] (0:ℝ)) (𝓝 (V 0*W 0)) := by
  classical
  let δ : ℝ := if X.BoundedVariation then X.drift/2 else 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0<X.drift := lt_of_not_ge (fun hh=>hX.1 ⟨hB,Or.inl hh⟩)
      exact ⟨by simp only [δ,if_pos hB]; linarith,fun _=>by simp only [δ,if_pos hB];linarith⟩
    · simpa [RefractedLevy2010.Standing,δ,hB]
  have hX' : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h=>hX.1 ⟨h.1,Or.inl h.2⟩
  obtain ⟨hDom,_,hOrd⟩ := Bridges.scalePairRootDomains X δ 1 hδ zero_le_one
  let p := Phi X.ψ 1
  have hp : 0<p := (hOrd one_pos).1
  have hR (θ : ℝ) (ht : p<θ) : 0≤θ ∧ 0<X.ψ θ ∧ 1<X.ψ θ := by
    have hθ : 0≤θ := (hp.trans ht).le
    have hψ : 1<X.ψ θ := (hDom.2 θ hθ).1 ht
    exact ⟨hθ,zero_lt_one.trans hψ,hψ⟩
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨_,hVmon,_⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  let C (x : ℝ) := ∫ s in Ioc (0:ℝ) x,W s*V (x-s)
  let J := deriv V
  let L (x : ℝ) := ∫ s in Ioi (0:ℝ),J s*W (x-s)
  have hPrim (z : ℝ) (hz : 0≤z) :
      IntegrableOn J (Ioc 0 z) ∧ V z=V 0+∫ s in Ioc (0:ℝ) z,J s := by
    have H := Bridges.scaleDerivativePrimitiveExact X hX' 1 zero_le_one V hV 0 z le_rfl hz
    simp only [zero_add] at H
    refine ⟨H.1,?_⟩
    dsimp only [J]
    linarith [H.2]
  have hD (x : ℝ) (hx : 0<x) : HasDerivAt C (V 0*W x+L x) x :=
    KLP2012.Bridges.causalScaleConvolutionDerivative W V hWmon hWn hW.1 hW.2.2.1 hVmon hV.2.2.1
      (fun z hz=>(hPrim z hz).1) (fun z hz=>(hPrim z hz).2) x hx
  have hCont : ContinuousOn C (Ioi 0) := fun x hx=>(hD x hx).continuousAt.continuousWithinAt
  have hInt (θ : ℝ) (ht : p<θ) : IntegrableOn (fun x=>Real.exp (-(θ*x))*C x) (Ioi 0) := by
    obtain ⟨hθ,hWΨ,hVΨ⟩ := hR θ ht
    exact positive_causal_convolution_laplace_integrable W V θ
      (hW.2.2.2.2 θ hθ hWΨ).1 (hV.2.2.2.2 θ hθ hVΨ).1
  have hEq := scale_resolvent_convolution_of_continuous_integrable X 0 1 p W V hW hV hR hCont hInt
  have hVC := scaleFunction_contDiff_one_of_standing X hX 1 one_pos V hV
  have H (x : ℝ) (hx : 0<x) : deriv V x-deriv W x=V 0*W x+L x := by
    have hdV := ((hVC.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
    have heq : W =ᶠ[𝓝 x] V-C := by
      filter_upwards [Ioi_mem_nhds hx] with z hz
      have H' := hEq z hz
      simp only [sub_zero,one_mul] at H'
      change W z=V z-C z
      linarith only [H']
    rw [((hdV.sub (hD x hx)).congr_of_eventuallyEq heq).deriv]
    ring
  obtain ⟨_,hLc⟩ := Bridges.localCausalConvolutionContinuous J W (measurable_deriv V)
    (fun _=>hVmon.deriv_nonneg) (fun t ht=>(hPrim t ht).1) hW.2.2.1 hW.1 (hWmon.monotoneOn _) hWn
  have hL0 : L 0=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := (volume : Measure ℝ))] with y hy
    simp [zero_sub,hW.1 _ (neg_neg_of_pos (mem_Ioi.mp hy))]
  have hL' : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 (L 0)) :=
      (show ContinuousAt L 0 from hLc.continuousAt).continuousWithinAt
    rwa [hL0] at H
  have hW0 : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
    (hW.2.2.1 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hLim : Tendsto (fun x=>V 0*W x+L x) (𝓝[>] (0:ℝ)) (𝓝 (V 0*W 0)) := by
    simpa only [add_zero] using (hW0.const_mul (V 0)).add hL'
  refine hLim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with x hx
  exact (H x hx).symm
