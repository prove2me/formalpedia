-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingPositiveThresholdFromScale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:09:08.776322+00:00
-- url     : https://prove2.me/submissions/ea9b8535-e09f-4f54-8bc3-30611b9872a9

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
import Theorems.hex_24.hex_3a.Thm_RefractedLevy2010_Bridges_creepingKernelPositiveThreshold
import Theorems.hex_9e.hex_7e.Thm_RefractedLevy2010_Bridges_gaussianScaleSecondDerivativeWeightedTail
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_72.hex_3c.Thm_RefractedLevy2010_Bridges_scaleDerivativeTailFormula
import Theorems.hex_aa.hex_98.Thm_RefractedLevy2010_Bridges_shiftedScaleDerivativeConvolution
import Theorems.hex_3e.hex_49.Thm_RefractedLevy2010_Bridges_subtractDeterministicDrift

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 750000

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous] (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b x q r : ℝ) (hδ : RefractedLevy2010.Standing X δ) (hb : 0<b) (hx : 0<x) (hq : 0<q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ=>X.ψ θ-δ*θ) q V) (hr : IsRoot (fun θ=>X.ψ θ-δ*θ) q r)
    (hDn : ∀ᵐ y ∂(volume : Measure ℝ),0≤downDensity W V δ b r x y) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0 -
      (∫⁻ y,ENNReal.ofReal (downDensity W V δ b r x y)*X.ν (Iio 0 ∩ {z | y+z<0})).toReal =
      if X.σ=0 then 0 else X.σ^2/2*(rightDeriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z)-
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0) := by
  classical
  obtain ⟨W',V',p,r',hW',hV',hp,hr',_⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
  obtain ⟨hp₀,hpr,_,_,_,hDen,_⟩ := Bridges.rootTiltScalesAndTails X δ b q hδ hb.le hq W V hW hV p r hp hr
  have hr₀ := hp₀.trans hpr
  obtain ⟨hDomain,_,_⟩ := Bridges.scalePairRootDomains X δ q hδ hq.le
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
  have hLip (a d : ℝ) (ha : 0<a) (had : a≤d) : ∃ K : ℝ≥0,LipschitzOnWith K W (Icc a d) := by
    by_cases hBV : X.BoundedVariation
    · exact Bridges.bvScaleInteriorLipschitz X hBV (hδ.1.trans (hδ.2 hBV)) q hq.le W hW a d ha had
    · have H := (scaleFunction_contDiff_one_of_unbounded_variation X q W hW hBV).mono
        (show Icc a d ⊆ Ioi (0:ℝ) from fun z hz=>ha.trans_le hz.1)
      exact H.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  have hC₂ (hσ : 0<X.σ) : ContDiffOn ℝ 2 W (Ioi 0) := by
    let S (z : ℝ) := Real.exp (-(p*z))*W z
    obtain ⟨m,β,K,g,hm,hK,hg,hgC,hSe,hge⟩ :=
      gaussian_esscher_C1_derivative_resolvent_of_positive_sigma X q hq W hW hσ p hp₀ hp.1.2 S (fun _ _=>rfl)
    exact gaussian_scale_C2_of_esscher_C1_resolvent X q hq W hW hσ p hp₀ S
      (fun _ _=>rfl) m β K g hm hK hg hgC hSe hge
  have hCD (hσ : 0<X.σ) : ContDiffOn ℝ 1 (deriv W) (Ioi 0) :=
    (hC₂ hσ).deriv_of_isOpen isOpen_Ioi (by decide)
  have hUBV (hσ : 0<X.σ) : ¬X.BoundedVariation := fun h=>hσ.ne' h.1
  have hRW : IntegrableOn (fun z=>Real.exp (-r*z)*W z) (Ioi b) := by
    have H := (hW.2.2.2.2 r hr₀.le (hRay r hpr)).1
    simpa only [neg_mul] using H.mono_set (Ioi_subset_Ioi hb.le)
  have hRI := (Bridges.scaleDerivativeTailFormula X hX q hq.le W hW b r hb.le hr₀ hRW).1
  have hRII (hσ : 0<X.σ) : IntegrableOn (fun z=>Real.exp (-r*z)*iteratedDeriv 2 W z) (Ioi b) := by
    have hG := Loeffen2008.Bridges.scaleHarmonicResidualUBV X (fun h=>hUBV hσ h.1)
      hcomplete q hq W hW (hUBV hσ) (hC₂ hσ)
    exact Bridges.gaussianScaleSecondDerivativeWeightedTail X W hWmon hWn (hC₂ hσ)
      hσ q b r hq.le hb hr₀.le hG hRW hRI
  have hd₀ : (X.σ^2/2)*W 0=0 := by
    by_cases H : X.σ=0
    · simp [H]
    · have hσ : 0<X.σ := lt_of_le_of_ne X.σ_nonneg (Ne.symm H)
      have h0 := Bridges.scaleOriginExactWithoutStanding X hX q hq.le W hW
      rw [if_neg (hUBV hσ)] at h0
      simp [h0]
  have hc : ContinuousOn (fun x=>(X.σ^2/2)*deriv W x) (Ioi 0) := by
    by_cases H : X.σ=0
    · simp [H,continuousOn_const]
    · exact continuousOn_const.mul (hCD (lt_of_le_of_ne X.σ_nonneg (Ne.symm H))).continuousOn
  have hCd (hσ' : X.σ≠0) (t : ℝ) (ht : b≤t) : AbsolutelyContinuousOnInterval (deriv W) b t := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact (hCD (lt_of_le_of_ne X.σ_nonneg (Ne.symm hσ'))).mono fun z hz=>hb.trans_le (uIcc_of_le ht ▸ hz).1
  have hDdif (hσ' : X.σ≠0) (t : ℝ) (ht : 0<t) : DifferentiableAt ℝ (deriv W) t :=
    ((hCD (lt_of_le_of_ne X.σ_nonneg (Ne.symm hσ'))).differentiableOn (by norm_num) t ht).differentiableAt
      (Ioi_mem_nhds ht)
  have hDC (hσ' : X.σ≠0) : IntervalIntegrable (fun z=>V (x-z)*iteratedDeriv 2 W z) volume b x := by
    by_cases hbx : b≤x
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hbx]
      apply ContinuousOn.mul
      · exact hV.2.2.1.comp (by fun_prop) (fun z hz=>mem_Ici.mpr (sub_nonneg.mpr hz.2))
      · have H := (hCD (lt_of_le_of_ne X.σ_nonneg (Ne.symm hσ'))).deriv_of_isOpen (m := 0) isOpen_Ioi (by decide)
        simpa only [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_zero] using H.continuousOn.mono
          (show Icc b x ⊆ Ioi (0:ℝ) from fun z hz=>hb.trans_le hz.1)
    · rw [intervalIntegrable_iff,uIoc_comm,uIoc_of_le (le_of_not_ge hbx)]
      apply (integrable_const (0:ℝ)).congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := (volume : Measure ℝ))] with z hz
      change 0=V (x-z)*iteratedDeriv 2 W z
      rw [hV.1 _ (sub_neg.mpr hz.1),zero_mul]
  rw [Bridges.creepingKernelPositiveThreshold X δ b x q r p hδ hb hx hq hr₀ hR hRay W V hW hV
    hDen.ne' hDn hLip hWc hVc hConv hc hd₀ hCd hDdif hDC (fun h=>hRII (lt_of_le_of_ne X.σ_nonneg (Ne.symm h)))]
  by_cases H : X.σ=0
  · simp [H]
  · rw [if_neg H]
    simp [rightDeriv,hx.ne']
