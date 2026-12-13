-- Prove2me | solution 1 for KLP2012.Bridges.derivativeBelowCandidate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:05:58.225297+00:00
-- url     : https://prove2.me/submissions/91d798c1-ac99-4aaa-9719-06209c141945

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_4f.hex_19.Thm_KLP2012_lemma2
import Theorems.hex_85.hex_8c.Thm_KLP2012_lemma3_threshold_boundary_corrected
import Theorems.hex_39.hex_28.Thm_KLP2012_lemma5
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
open scoped ContDiff
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (Wtilde : ℝ → ℝ)
    (hWtilde : IsScale (fun θ => X.ψ θ - δ*θ) q Wtilde)
    (p φ : ℝ) (hp : IsRoot X.ψ q p)
    (hφ : IsRoot (fun θ => X.ψ θ - δ*θ) q φ)
    (hcm : CompletelyMonotoneDensity X)
    (a : ℝ) (ha : IsGreatest (aMinimizers W) a)
    (b : ℝ) (hb : IsGreatest (bMinimizers Wtilde W q δ φ) b) :
    ∀ x, 0<x → x≤b → 1≤deriv (refractionValue Wtilde W q δ φ b) x := by
  intro x hx hxb
  have hbP : 0<b := hx.trans_le hxb
  let H := hFunction Wtilde W q δ φ b
  let v := refractionValue Wtilde W q δ φ b
  have hstar : bStar Wtilde W q δ φ=b := hb.csSup_eq
  have hAstar : aStar W=a := ha.csSup_eq
  obtain ⟨⟨F,hF,hEF⟩,hDW,_,_,hDdec,_⟩ := KLP2012.lemma2 X hX q hq W hW hcm p hp
  have hWC : ContDiffOn ℝ ⊤ W (Ioi 0) := by
    have Hexp : ContDiff ℝ ⊤ (fun x : ℝ => (deriv X.ψ p)⁻¹ * Real.exp (p*x)) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    exact (Hexp.contDiffOn.sub hF.1).congr (fun t ht=>hEF t ht)
  have hWdx := ((hWC.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have HH := KLP2012.lemma3_threshold_boundary_corrected X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha
  have hba : b≤a := hstar ▸ HH.2.2.1
  have hdH := HH.2.2.2.2.2.2.1 b hbP
  have hLoc : IsLocalMin (hFunction Wtilde W q δ φ) b := by
    filter_upwards [Ioi_mem_nhds hbP] with t ht
    exact hb.1.2 t (mem_Ioi.mp ht).le
  obtain ⟨hp0,hpφ,_⟩ := RefractedLevy2010.Bridges.rootTiltScalesAndTails X δ b q hδ hbP.le hq W Wtilde hW hWtilde p φ hp hφ
  have hFit : deriv W b=H := by
    have Hzero := hLoc.deriv_eq_zero
    rw [hdH] at Hzero
    have Z := (mul_eq_zero.mp Hzero).resolve_left (hp0.trans hpφ).ne'
    change deriv W b=hFunction Wtilde W q δ φ b
    linarith
  have hH : 0<H := hFit ▸ hDW b hbP
  have hS : SufficientlySmooth X v := by
    simpa only [hstar,v] using KLP2012.lemma5 X hX δ hδ q hq W hW Wtilde hWtilde p φ hp hφ hcm a ha
      (by simpa only [hstar] using hb)
  have hd : DifferentiableAt ℝ v x := by
    by_cases hB : X.BoundedVariation
    · exact ((hS.1 hB).differentiableOn one_ne_zero x hx).differentiableAt (Ioi_mem_nhds hx)
    · exact ((hS.2 hB).differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx)
  have hv : HasDerivWithinAt v (deriv W x / H) (Iic x) x :=
    hWdx.div_const H |>.hasDerivWithinAt |>.congr_of_mem
      (fun t ht=>KLP2012.Bridges.valueBelowThreshold W Wtilde q δ φ b t hWtilde.1 ((mem_Iic.mp ht).trans hxb))
      (mem_Iic.mpr le_rfl)
  change 1≤deriv v x
  rw [←hd.derivWithin (uniqueDiffWithinAt_Iic x),hv.derivWithin (uniqueDiffWithinAt_Iic x),le_div_iff₀ hH,one_mul,←hFit]
  rcases lt_or_eq_of_le hxb with hp'|he
  · exact (hDdec x b hx hp' (hAstar.symm ▸ hba)).le
  · simp [he]
