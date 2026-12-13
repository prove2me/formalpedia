-- Prove2me | solution 1 for KLP2012.example1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:35:43.439386+00:00
-- url     : https://prove2.me/submissions/a4d97a5e-c19f-4825-b65c-93b4d4d5da06

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_b6.hex_e8.Thm_KLP2012_Bridges_erlangAnalyticCore
import Theorems.hex_41.hex_63.Thm_KLP2012_Bridges_strictThresholdFromConvexScale
import Theorems.hex_16.hex_14.Thm_KLP2012_Bridges_constantRateValue
import Theorems.hex_c1.hex_57.Thm_KLP2012_Bridges_policyValueLeOptimal
import Theorems.hex_ac.hex_03.Thm_KLP2012_Bridges_zeroThresholdStrictDelayImprovement
import Theorems.hex_b7.hex_8c.Thm_KLP2012_Bridges_valueBelowThreshold
import Theorems.hex_c1.hex_bc.Thm_KLP2012_refraction_value
import Theorems.hex_aa.hex_10.Thm_RefractedLevy2010_Bridges_rootTiltScalesAndTails
import Theorems.hex_c4.hex_7c.Thm_RefractedLevy2010_Bridges_bvScaleOriginExact
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (δ : ℝ) (hδ : Standing X δ)
    (W Wtilde : ℝ → ℝ)
    (hW : IsScaleFunction X (1/10) W)
    (hWt : IsScale (fun θ => X.ψ θ - (2059/100)*θ) (1/10) Wtilde)
    (hBV : X.BoundedVariation) (hc : X.drift = 2067/100)
    (hdensity : LevyDensity X (fun z => 10*z*Real.exp (-z)))
    (hψ : ∀ θ ≥ (0 : ℝ),
      X.ψ θ = (2067/100)*θ - 10*(1-((1+θ)⁻¹)^2))
    (p φ : ℝ)
    (hp : IsRoot X.ψ (1/10) p)
    (hφ : IsRoot (fun θ => X.ψ θ - (2059/100)*θ) (1/10) φ) :
    (∀ x > (0 : ℝ), 0 < iteratedDeriv 2 W x) ∧
      (∀ b ≥ (0 : ℝ), ∀ y > b,
        hFunction Wtilde W (1/10) (2059/100) φ b <
          hFunction Wtilde W (1/10) (2059/100) φ y) ∧
      bStar Wtilde W (1/10) (2059/100) φ = 0 ∧
      1 < deriv (refractionValue Wtilde W (1/10) (2059/100) φ 0) (315/100) ∧
      (∀ b ≥ (0 : ℝ), ∀ U : ℝ → ℝ≥0 → Ω → ℝ,
        RefractionFamily X (2059/100) b U →
          ¬ (∀ x ≥ (0 : ℝ),
            strategyValue X (1/10) x (2059/100)
              (refractionRate b (2059/100) (U x)) =
              optimalValue X (1/10) (2059/100) x)) := by 
  let D : ℝ := 2059/100
  let q : ℝ := 1/10
  have hδ0 : Standing X D := ⟨by norm_num [D],fun _=>by dsimp [D]; rw [hc]; norm_num⟩
  have hq : 0<q := by norm_num [q]
  obtain ⟨hWC,hCurv,hGain⟩ := KLP2012.Bridges.erlangAnalyticCore X hc W Wtilde hW hWt hψ p φ hp hφ
  obtain ⟨hp0,hpφ,_,_,hTail,hTail0,_⟩ :=
    RefractedLevy2010.Bridges.rootTiltScalesAndTails X D 0 q hδ0 le_rfl hq W Wtilde hW hWt p φ hp hφ
  have hφ0 := hp0.trans hpφ
  have hh0 : 0<hFunction Wtilde W q D φ 0 := by
    have h := mul_pos hφ0 hTail0
    simpa only [hFunction,RefractedLevy2010.tailLaplace,mul_zero,Real.exp_zero,mul_one] using h
  obtain ⟨hInc,hB⟩ := KLP2012.Bridges.strictThresholdFromConvexScale W Wtilde q D φ hφ0 hWC hCurv hTail
  refine ⟨hCurv,hInc,hB,hGain,?_⟩
  intro b hb U hU hOpt
  rcases hb.eq_or_lt with h | h
  · subst b
    obtain ⟨l,hL,hStrict⟩ := KLP2012.Bridges.zeroThresholdStrictDelayImprovement X hX δ hδ W Wtilde hW hWt
      hBV hc hdensity hψ p φ hp hφ hGain
    have hx : 0≤(315/100:ℝ) := by norm_num
    have hv := (KLP2012.refraction_value X hX D hδ0 q hq W hW Wtilde hWt p φ hp hφ 0 le_rfl hh0 U hU).1 _ hx
    have hm := KLP2012.Bridges.policyValueLeOptimal X q D _ hq hδ0.1.le hx l hL
    exact (hStrict.trans_le hm).not_ge (hv.symm.trans (hOpt _ hx)).ge
  · have hH := hInc 0 le_rfl b h
    have hhB := hh0.trans hH
    have hv := (KLP2012.refraction_value X hX D hδ0 q hq W hW Wtilde hWt p φ hp hφ b hb hhB U hU).1 0 le_rfl
    have ⟨hL,hLV⟩ := KLP2012.Bridges.constantRateValue X D q p φ hδ0 hq W Wtilde hW hWt hp hφ 0 le_rfl
    have hvb := KLP2012.Bridges.valueBelowThreshold W Wtilde q D φ b 0 hWt.1 hb
    have hv0 := KLP2012.Bridges.valueBelowThreshold W Wtilde q D φ 0 0 hWt.1 le_rfl
    have hDrift : 0<X.drift := by rw [hc]; norm_num
    have hW0 : 0<W 0 := by rw [RefractedLevy2010.Bridges.bvScaleOriginExact X q hq.le hBV hDrift W hW]; exact inv_pos.mpr hDrift
    have hs : refractionValue Wtilde W q D φ b 0 < refractionValue Wtilde W q D φ 0 0 := by
      rw [hvb,hv0]
      exact div_lt_div_of_pos_left hW0 hh0 hH
    have hm := KLP2012.Bridges.policyValueLeOptimal X q D 0 hq hδ0.1.le le_rfl _ hL
    exact (hs.trans_le (hLV ▸ hm)).not_ge (hv.symm.trans (hOpt 0 le_rfl)).ge
