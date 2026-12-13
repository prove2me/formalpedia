-- Prove2me | solution 1 for KLP2012.Bridges.gaussianOriginDerivativeAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:45:34.602656+00:00
-- url     : https://prove2.me/submissions/752d450c-5096-4233-95e5-d492f3c51065

import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_74.hex_5e.Thm_KLP2012_Bridges_zeroDiscountDerivativeReadback
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_03.hex_62.Thm_AvramDividend_Classical_gaussian_scale_right_derivative_of_positive_esscher_root
import Mathlib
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
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (0 < X.σ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) (𝓝 (2 / X.σ ^ 2))) := by
  intro hσ
  have hB : ¬X.BoundedVariation := fun h=>hσ.ne' h.1
  have hδ : RefractedLevy2010.Standing X 1 := ⟨one_pos,fun h=>(hB h).elim⟩
  have hRoot {s : ℝ} (hs : 0<s) (V : ℝ → ℝ) (hV : IsScaleFunction X s V) :
      Tendsto (deriv V) (𝓝[>] (0:ℝ)) (𝓝 (2/X.σ^2)) := by
    obtain ⟨_,_,p,_,_,_,hp,_,_⟩ := RefractedLevy2010.scalePair X 1 hδ s hs.le
    have hp0 : 0<p := by
      have H := hp.1.1
      by_contra hn
      have he : p=0 := le_antisymm (le_of_not_gt hn) H
      have hpq := hp.1.2
      rw [he] at hpq
      simp [SpectrallyNegativeLevy.ψ,laplaceExponent] at hpq
      linarith
    exact gaussian_scale_right_derivative_of_positive_esscher_root X s hs V hV hσ p hp0 hp.1.2
  rcases eq_or_lt_of_le hq with rfl|hpos
  · obtain ⟨V,_,_,_,hV,_,_,_,_⟩ := RefractedLevy2010.scalePair X 1 hδ 1 zero_le_one
    have H := KLP2012.Bridges.zeroDiscountDerivativeReadback X hX W V hW hV
    have hW0 := RefractedLevy2010.Bridges.scaleOriginExactWithoutStanding X (fun h=>hB h.1) 0 le_rfl W hW
    simp only [if_neg hB] at hW0
    rw [hW0,mul_zero] at H
    have HH := (hRoot one_pos V hV).sub H
    simp only [sub_zero] at HH
    refine HH.congr' ?_
    exact Eventually.of_forall fun y=>by ring
  · exact hRoot hpos W hW
