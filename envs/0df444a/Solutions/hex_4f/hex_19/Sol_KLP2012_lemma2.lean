-- Prove2me | solution 1 for KLP2012.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:33:30.857205+00:00
-- url     : https://prove2.me/submissions/cac23fa8-e08f-46be-b369-fda7b6ae3147

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_e6.hex_fb.Thm_Noba2018_Periodic_cmScaleMixture
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_4f.hex_3d.Thm_AvramDividend_Classical_scaleDeriv_tendsto_atTop
import Theorems.hex_15.hex_41.Thm_KLP2012_Bridges_completelyMonotoneMixture
import Theorems.hex_a1.hex_17.Thm_KLP2012_Bridges_logConvexScaleFromMixture
import Theorems.hex_95.hex_df.Thm_KLP2012_Bridges_scaleMixtureNotZero
import Theorems.hex_de.hex_be.Thm_KLP2012_Bridges_strictConvexMinimumWithOrigin
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Kyprianou.Ch08
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hcm : CompletelyMonotoneDensity X)
    (p : ℝ) (hp : IsRoot X.ψ q p) :
    (∃ f : ℝ → ℝ, CompletelyMonotone f ∧
        ∀ x > (0 : ℝ),
          W x = (deriv X.ψ p)⁻¹ * Real.exp (p*x) - f x) ∧
      (∀ x > (0 : ℝ), 0 < deriv W x) ∧
      StrictConvexOn ℝ (Ioi 0) (fun x => Real.log (deriv W x)) ∧
      IsGreatest (aMinimizers W) (aStar W) ∧
      (∀ x y : ℝ, 0 < x → x < y → y ≤ aStar W →
        deriv W y < deriv W x) ∧
      (∀ x y : ℝ, aStar W ≤ x → x < y →
        deriv W x < deriv W y) := by
  classical
  let δ : ℝ := if X.BoundedVariation then X.drift/2 else 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0<X.drift := lt_of_not_ge (fun hh=>hX.1 ⟨hB,Or.inl hh⟩)
      exact ⟨by simp only [δ,if_pos hB]; linarith,fun _=>by simp only [δ,if_pos hB];linarith⟩
    · simpa [RefractedLevy2010.Standing,δ,hB]
  obtain ⟨hDom,_,hOrder⟩ :=
    RefractedLevy2010.Bridges.scalePairRootDomains X δ q hδ hq.le
  have hf : Noba2018.Periodic.phi X q=p := hp.csSup_eq
  have hf' : Phi X.ψ q=p := hp.csSup_eq
  have hp0 : 0<p := hf' ▸ (hOrder hq).1
  have hR (θ : ℝ) (hθ : p<θ) : q<X.ψ θ :=
    (hDom.2 θ (hp0.trans hθ).le).1 (hf'.symm ▸ hθ)
  obtain ⟨hc,μ,hμ,_,_⟩ := Noba2018.Periodic.cmScaleMixture X q hq W hW hcm
    (hf.symm ▸ hp0) (hf.symm ▸ hp.1.2) (hf.symm ▸ hR)
  rw [hf] at hc
  letI : IsFiniteMeasure μ := hμ.1
  have hM (x : ℝ) (hx : 0<x) : W x=(deriv X.ψ p)⁻¹*Real.exp (p*x)-
      ∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ := by
    have H := hμ.2.2 x hx
    rw [hf,div_eq_mul_inv,mul_comm (Real.exp (p*x))] at H
    exact H
  have hn := KLP2012.Bridges.scaleMixtureNotZero X hX.1 q p _ hp0.le (inv_pos.mpr hc) hR W hW μ hM
  obtain ⟨hPos,hLog⟩ := KLP2012.Bridges.logConvexScaleFromMixture μ hn _ p (inv_pos.mpr hc) hp0 W hM
  have hD : StrictConvexOn ℝ (Ioi 0) (deriv W) := by
    refine ⟨convex_Ioi 0,?_⟩
    intro x hx y hy hxy c d hc hd hcd
    have hxy0 : c • x+d • y ∈ Ioi (0:ℝ) := (convex_Ioi 0) hx hy hc.le hd.le hcd
    calc
      deriv W (c • x+d • y) = Real.exp (Real.log (deriv W (c • x+d • y))) := (Real.exp_log (hPos _ hxy0)).symm
      _ < Real.exp (c • Real.log (deriv W x)+d • Real.log (deriv W y)) :=
        Real.exp_lt_exp.mpr (hLog.2 hx hy hxy hc hd hcd)
      _ ≤ c • Real.exp (Real.log (deriv W x))+d • Real.exp (Real.log (deriv W y)) :=
        convexOn_exp.2 trivial trivial hc.le hd.le hcd
      _ = _ := by rw [Real.exp_log (hPos x hx),Real.exp_log (hPos y hy)]
  have hD0 : deriv W 0=0 := by
    by_cases hD0 : DifferentiableAt ℝ W 0
    · have hZ : W =ᶠ[𝓝[<] (0:ℝ)] fun _=>0 := by
        filter_upwards [self_mem_nhdsWithin (s := Iio (0:ℝ))] with x hx
        exact hW.1 x hx
      have hL : Tendsto W (𝓝[<] (0:ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hZ.symm
      have hW0 := tendsto_nhds_unique hD0.continuousAt.continuousWithinAt hL
      have hL' : Tendsto (slope W 0) (𝓝[<] (0:ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hZ] with x hx
        simp [slope,hx,hW0]
      exact tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_left_right.mp hD0.hasDerivAt).1 hL'
    · exact deriv_zero_of_not_differentiableAt hD0
  have hC : ContinuousOn (deriv W) (Ioi 0) := hD.convexOn.continuousOn isOpen_Ioi
  have H := KLP2012.Bridges.strictConvexMinimumWithOrigin (deriv W) hC hD
    (scaleDeriv_tendsto_atTop X hX q hq W hW) hPos hD0.le
  exact ⟨⟨fun x=>∫ t in Ioi (0:ℝ),Real.exp (-x*t) ∂μ,
    KLP2012.Bridges.completelyMonotoneMixture μ,hM⟩,hPos,hLog,H⟩
