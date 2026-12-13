-- Prove2me | solution 1 for RefractedLevy2010.Bridges.gaussianZeroThresholdReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:09:08.675026+00:00
-- url     : https://prove2.me/submissions/48c5fb40-7122-43c1-bb1d-ebb450df29b7

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_fa.hex_e6.Thm_AvramDividend_Classical_gaussian_esscher_C1_derivative_resolvent_of_positive_sigma
import Theorems.hex_c4.hex_1b.Thm_AvramDividend_Classical_gaussian_scale_C2_of_esscher_C1_resolvent
import Theorems.hex_fa.hex_33.Thm_AvramDividend_Classical_scaleFunction_contDiff_one_of_unbounded_variation
import Theorems.hex_67.hex_55.Thm_Loeffen2008_Bridges_scaleHarmonicResidualUBV
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_0f.hex_a2.Thm_RefractedLevy2010_Bridges_bvScaleInteriorLipschitz
import Theorems.hex_11.hex_24.Thm_RefractedLevy2010_Bridges_classicalScaleGlobalShape
import Theorems.hex_9e.hex_7e.Thm_RefractedLevy2010_Bridges_gaussianScaleSecondDerivativeWeightedTail
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

import Theorems.hex_be.hex_32.Thm_AvramDividend_Classical_gaussian_scale_derivative_continuous_corrected_on_nonnegative
import Theorems.hex_bb.hex_2c.Thm_AvramDividend_Classical_avram_wave3_05_source_gaussian_Wsecond_weighted
import Theorems.hex_96.hex_2a.Thm_RefractedLevy2010_Bridges_correctedScaleDerivativeAC
import Theorems.hex_d0.hex_fd.Thm_RefractedLevy2010_Bridges_gaussianScaleDerivativeConvolution
import Theorems.hex_69.hex_9c.Thm_RefractedLevy2010_Bridges_weightedIntegrableExponentialTransfer
import Theorems.hex_ee.hex_7e.Thm_RefractedLevy2010_Bridges_zeroThresholdScaleReadback
import Theorems.hex_aa.hex_98.Thm_RefractedLevy2010_Bridges_shiftedScaleDerivativeConvolution
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hσ : 0<X.σ) :
    deriv V x-r*V x = rightDeriv W x+δ*(∫ z in (0:ℝ)..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r 0/tailLaplace (deriv W) r 0*w W V δ 0 x 0 := by
  classical
  obtain ⟨W',V',p,r',hW',hV',hp,hr',_⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
  obtain ⟨hp₀,hpr,_,_,hRI,hDen,_⟩ := Bridges.rootTiltScalesAndTails X δ 0 q hδ le_rfl hq W V hW hV p r hp hr
  have hr₀ := hp₀.trans hpr
  obtain ⟨hDomain,hDomY,_⟩ := Bridges.scalePairRootDomains X δ q hδ hq.le
  have hpPhi : Phi X.ψ q = p := hp.csSup_eq
  have hRay (θ : ℝ) (ht : p<θ) : q<X.ψ θ :=
    (hDomain.2 θ (hp₀.trans ht).le).1 (hpPhi.symm ▸ ht)
  have hX : ¬(X.BoundedVariation ∧ X.drift≤0) := fun h => (hδ.1.trans (hδ.2 h.1)).not_ge h.2
  have hR : X.ψ r-q=δ*r := by have H := hr.1.2; change X.ψ r-δ*r=q at H; linarith
  obtain ⟨hWm,hWmon,hWn⟩ := Bridges.classicalScaleGlobalShape W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
  obtain ⟨hVm,hVmon,hVn⟩ := Bridges.classicalScaleGlobalShape V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2.1
  obtain ⟨Y,_,hσY,hνY,hψY,hdY⟩ := Bridges.subtractDeterministicDrift X δ
  have hY : ¬(Y.BoundedVariation ∧ Y.drift≤0) := fun h => by
    have hBV : X.BoundedVariation := by simpa only [SpectrallyNegativeLevy.BoundedVariation,hσY,hνY] using h.1
    have hh : 0<Y.drift := by rw [hdY]; exact sub_pos.mpr (hδ.2 hBV)
    exact hh.not_ge h.2
  have hVY : IsScaleFunction Y q V := by
    refine ⟨hV.1,hV.2.1,hV.2.2.1,hV.2.2.2.1,?_⟩
    intro θ hθ H
    simpa only [hψY,neg_mul] using hV.2.2.2.2 θ hθ (by simpa only [hψY] using H)
  have hWc := Bridges.scaleAbsolutelyContinuous X hX q hq.le W hW
  have hVc := Bridges.scaleAbsolutelyContinuous Y hY q hq.le V hVY
  have hConv := Bridges.shiftedScaleDerivativeConvolution X δ q hδ hq.le W V hW hV
    (fun t ht=>by
      have H := (hVc 0 t le_rfl ht).intervalIntegrable_deriv
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at H
      exact H) hVmon (fun θ hθ hqθ => by
      have hh : IntegrableOn (fun z=>Real.exp (-θ*z)*V z) (Ioi 0) :=
        (hV.2.2.2.2 θ hθ.le hqθ).1
      simpa only [mul_zero,Real.exp_zero,one_mul] using
        Bridges.scaleDerivativeTailFormula Y hY q hq.le V hVY 0 θ le_rfl hθ hh)
  have hC₂ (hσ : 0<X.σ) : ContDiffOn ℝ 2 W (Ioi 0) := by
    let S (z : ℝ) := Real.exp (-(p*z))*W z
    obtain ⟨m,β,K,g,hm,hK,hg,hgC,hSe,hge⟩ :=
      gaussian_esscher_C1_derivative_resolvent_of_positive_sigma X q hq W hW hσ p hp₀ hp.1.2 S (fun _ _=>rfl)
    exact gaussian_scale_C2_of_esscher_C1_resolvent X q hq W hW hσ p hp₀ S
      (fun _ _=>rfl) m β K g hm hK hg hgC hSe hge
  have hCD (hσ : 0<X.σ) : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    (hC₂ hσ).deriv_of_isOpen isOpen_Ioi (by decide)
  have hUBV (hσ : 0<X.σ) : ¬X.BoundedVariation := fun h=>hσ.ne' h.1

  have hRp : Phi (fun θ=>X.ψ θ-δ*θ) q = r := hr.csSup_eq
  have hSY (θ : ℝ) (ht : r<θ) : q<X.ψ θ-δ*θ :=
    (hDomY.2 θ (hr₀.trans ht).le).1 (hRp.symm ▸ ht)
  have hVσ : 0<Y.σ := by simpa only [hσY] using hσ
  have hcV : ContinuousOn (deriv V) (Ioi 0) :=
    ((scaleFunction_contDiff_one_of_unbounded_variation Y q V hVY (fun h=>hVσ.ne' h.1)).deriv_of_isOpen (m := 0) isOpen_Ioi (by decide)).continuousOn
  let g := 2/X.σ^2
  let J := deriv (deriv W)
  have hmJ : Measurable J := measurable_deriv _
  have hZeroW : W 0=0 := by
    have H := Bridges.scaleOriginExactWithoutStanding X hX q hq.le W hW
    rwa [if_neg (hUBV hσ)] at H
  have hZeroV : V 0=0 := by
    have H := Bridges.scaleOriginExactWithoutStanding Y hY q hq.le V hVY
    rwa [if_neg (fun h=>hVσ.ne' h.1)] at H
  have hcW := gaussian_scale_derivative_continuous_corrected_on_nonnegative X q hq W hW hσ
  have hJr : IntegrableOn (fun z=>Real.exp (-r*z)*J z) (Ioi 0) := by
    obtain ⟨a,ha⟩ := avram_wave3_05_source_gaussian_Wsecond_weighted X q hq W hW hσ p hp₀ hp.1.2
    let θ := max a p+1
    have ht₁ : a≤θ := by dsimp [θ]; linarith [le_max_left a p]
    have ht₂ : p<θ := by dsimp [θ]; linarith [le_max_right a p]
    have hb : IntegrableOn (fun z=>Real.exp (-θ*z)*J z) (Ioi 0) := by
      simpa only [neg_mul,J] using ha θ ht₁ (hp₀.trans ht₂).le (hRay θ ht₂)
    have hNear := (Bridges.weightedIntegrableExponentialTransfer J hmJ θ r 1 hb).1
    have hWR : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi 1) := by
      simpa only [neg_mul] using ((hW.2.2.2.2 r hr₀.le (hRay r hpr)).1.mono_set
        (Ioi_subset_Ioi (show (0:ℝ)≤1 by norm_num)))
    have hG := Loeffen2008.Bridges.scaleHarmonicResidualUBV X (fun h=>hUBV hσ h.1)
      hcomplete q hq W hW (hUBV hσ) (hC₂ hσ)
    have hFar : IntegrableOn (fun z=>Real.exp (-r*z)*J z) (Ioi 1) := by
      simpa only [J,iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using
        Bridges.gaussianScaleSecondDerivativeWeightedTail X W hWmon hWn (hC₂ hσ)
          hσ q 1 r hq.le one_pos hr₀.le hG hWR
          (hRI.mono_set (Ioi_subset_Ioi (show (0:ℝ)≤1 by norm_num)))
    have H := hNear.union hFar
    rwa [Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num)] at H
  have hJθ (θ : ℝ) (ht : r≤θ) := (Bridges.weightedIntegrableExponentialTransfer J hmJ r θ 0 hJr).2 ht
  have hDθ (θ : ℝ) (ht : r<θ) :
      IntegrableOn (fun z=>Real.exp (-θ*z)*deriv W z) (Ioi 0) ∧
      tailLaplace (deriv W) θ 0=θ*tailLaplace W θ 0 := by
    have hWθ : IntegrableOn (fun z=>Real.exp (-θ*z)*W z) (Ioi 0) := by
      simpa only [neg_mul] using (hW.2.2.2.2 θ (hr₀.trans ht).le (hRay θ (hpr.trans ht))).1
    simpa only [hZeroW,mul_zero,sub_zero,Real.exp_zero,one_mul] using
      Bridges.scaleDerivativeTailFormula X hX q hq.le W hW 0 θ le_rfl (hr₀.trans ht) hWθ
  have hWJ (θ : ℝ) (ht : r≤θ) (hD : IntegrableOn (fun z=>Real.exp (-θ*z)*deriv W z) (Ioi 0)) :
      tailLaplace J θ 0=θ*tailLaplace (deriv W) θ 0-g :=
    (Bridges.correctedScaleDerivativeAC W g θ (hCD hσ) hcW hD (hJθ θ ht)).2
  have Hconv := Bridges.gaussianScaleDerivativeConvolution W V δ g r hr₀.le hV.1 hV.2.2.1 hVmon hVn
    (hCD hσ).continuousOn hcV (fun t _=>by
      simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,J] using
        (Bridges.weightedIntegrableExponentialTransfer J hmJ r 0 t hJr).1)
    (fun θ ht=>by
      have hθ := (hr₀.trans ht)
      obtain ⟨hIW,hLW⟩ := hDθ θ ht
      have hQ := hSY θ ht
      have hQ' := hRay θ (hpr.trans ht)
      obtain ⟨hv,hvL⟩ := hV.2.2.2.2 θ hθ.le hQ
      have hvi : IntegrableOn (fun z=>Real.exp (-θ*z)*V z) (Ioi 0) := by simpa only [neg_mul] using hv
      obtain ⟨hdv,hdvL⟩ := Bridges.scaleDerivativeTailFormula Y hY q hq.le V hVY 0 θ le_rfl hθ hvi
      simp only [hZeroV,mul_zero,Real.exp_zero,one_mul,sub_zero] at hdvL
      refine ⟨hIW,hdv,hvi,hJθ θ ht.le,hWJ θ ht.le hIW,?_⟩
      have hwL : tailLaplace W θ 0=(X.ψ θ-q)⁻¹ := by
        simpa only [tailLaplace,neg_mul] using (hW.2.2.2.2 θ hθ.le hQ').2
      have hvL' : tailLaplace V θ 0=(X.ψ θ-δ*θ-q)⁻¹ := hvL
      rw [hLW,hdvL,hwL,hvL']
      generalize hA : X.ψ θ - q = A
      generalize hB : X.ψ θ - δ*θ - q = B
      have ha : A≠0 := hA ▸ (sub_pos.mpr hQ').ne'
      have hb : B≠0 := hB ▸ (sub_pos.mpr hQ).ne'
      have hAB : A = B+δ*θ := by linarith only [hA,hB]
      field_simp [ha,hb]
      rw [hAB]
      <;> ring)
    x hx
  obtain ⟨_,hc0,hw,_⟩ := Bridges.zeroThresholdScaleReadback X δ q r x hδ hq.le hr₀ hx hR W V hW hV
    (hWc 0 x le_rfl hx.le) (hVc 0 x le_rfl hx.le) (hConv x hx)
  have hWrJ := hWJ r le_rfl hRI
  rw [hZeroW,sub_zero] at hc0
  rw [hZeroW,mul_zero,sub_zero,one_mul] at hw
  simp only [rightDeriv,if_neg hx.ne',iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero]
  change deriv V x-r*V x=deriv W x+δ*(∫ z in (0:ℝ)..x,V (x-z)*J z)-
    tailLaplace J r 0/tailLaplace (deriv W) r 0*w W V δ 0 x 0
  rw [Hconv,hWrJ,hc0,hw]
  have hδ' := hδ.1.ne'
  field_simp
  ring
