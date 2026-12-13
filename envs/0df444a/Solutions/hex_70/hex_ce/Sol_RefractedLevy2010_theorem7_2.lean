-- Prove2me | solution 2 for RefractedLevy2010.theorem7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:09:04.519306+00:00
-- url     : https://prove2.me/submissions/2e95ffe7-ccdf-406f-aa7c-40f7bf2257f7

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_dd.hex_09.Thm_RefractedLevy2010_Bridges_creepingAsExitMinusJumps
import Theorems.hex_63.hex_3c.Thm_RefractedLevy2010_Bridges_creepingKernelImmediateUBV
import Theorems.hex_ef.hex_a2.Thm_RefractedLevy2010_Bridges_bvCreepingOriginCancellation
import Theorems.hex_6b.hex_dc.Thm_RefractedLevy2010_Bridges_creepingPositiveThresholdFromScale
import Theorems.hex_09.hex_b4.Thm_RefractedLevy2010_Bridges_creepingZeroThresholdShifted
import Theorems.hex_53.hex_bb.Thm_RefractedLevy2010_Bridges_gaussianZeroThresholdReadback
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_f6.hex_6f.Thm_RefractedLevy2010_Bridges_scalePairRootDomains
import Theorems.hex_0f.hex_a2.Thm_RefractedLevy2010_Bridges_bvScaleInteriorLipschitz
import Theorems.hex_e0.hex_d6.Thm_RefractedLevy2010_Bridges_scaleAbsolutelyContinuous
import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_71.hex_c7.Thm_RefractedLevy2010_theorem5_down
import Theorems.hex_65.hex_c5.Thm_RefractedLevy2010_theorem6_down
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 < q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (r : ℝ) (hr : IsRoot (fun θ => X.ψ θ - δ*θ) q r)
    (hx : 0 ≤ x) (hb : 0 ≤ b) :
    exitValue P q (lower U 0)
      {ω | U (lower U 0 ω).toNNReal ω = 0} =
      if x = 0 ∧ ¬ X.BoundedVariation then 1
      else if X.σ = 0 then 0
      else X.σ^2/2 * (rightDeriv W x +
        δ * (∫ z in b..x, V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b / tailLaplace (deriv W) r b *
          w W V δ b x 0) := by
  have hD := RefractedLevy2010.theorem6_down X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb
  rw [Bridges.creepingAsExitMinusJumps X δ b x hx U hU q hq.le _ hD,
    RefractedLevy2010.theorem5_down X hcomplete δ hδ b x U hU q hq W V hW hV r hr hx hb]
  have hDn := hD.2.1
  rcases eq_or_lt_of_le hx with rfl|hx'
  · by_cases hBV : X.BoundedVariation
    · simp only [hBV,not_true_eq_false,and_false,if_false,hBV.1,if_true]
      obtain ⟨W',V',p,r',hW',hV',hp,hr',_⟩ := RefractedLevy2010.scalePair X δ hδ q hq.le
      obtain ⟨hp₀,hpr,_,_,_,hDen,_⟩ := Bridges.rootTiltScalesAndTails X δ b q hδ hb hq W V hW hV p r hp hr
      have hX : ¬(X.BoundedVariation ∧ X.drift≤0) :=
        fun h => (hδ.1.trans (hδ.2 h.1)).not_ge h.2
      obtain ⟨hDom,_,_⟩ := Bridges.scalePairRootDomains X δ q hδ hq.le
      have hpPhi : Phi X.ψ q = p := hp.csSup_eq
      have hRay (θ : ℝ) (ht : p<θ) : q<X.ψ θ :=
        (hDom.2 θ (hp₀.trans ht).le).1 (hpPhi.symm ▸ ht)
      have hR : X.ψ r-q=δ*r := by have H := hr.1.2; change X.ψ r-δ*r=q at H; linarith
      exact Bridges.bvCreepingOriginCancellation X δ b q r p hδ hb hq (hp₀.trans hpr) hBV hR hRay
        W V hW hV hDen.ne' hDn
        (Bridges.bvScaleInteriorLipschitz X hBV (hδ.1.trans (hδ.2 hBV)) q hq.le W hW)
        (Bridges.scaleAbsolutelyContinuous X hX q hq.le W hW)
    · simp only [hBV,not_false_eq_true,true_and,eq_self,if_true]
      exact Bridges.creepingKernelImmediateUBV X δ b q hδ hq W V hW hV r hb hBV
  · simp only [hx'.ne',false_and,if_false]
    rcases eq_or_lt_of_le hb with rfl|hb'
    · rw [Bridges.creepingZeroThresholdShifted X δ x q r hδ hx' hq W V hW hV hr hDn]
      by_cases hσ : X.σ=0
      · simp [hσ]
      · rw [if_neg hσ,Bridges.gaussianZeroThresholdReadback X hcomplete δ x q r hδ hx' hq W V hW hV hr
          (lt_of_le_of_ne X.σ_nonneg (Ne.symm hσ))]
    · exact Bridges.creepingPositiveThresholdFromScale X hcomplete δ b x q r hδ hb' hx' hq W V hW hV hr hDn
