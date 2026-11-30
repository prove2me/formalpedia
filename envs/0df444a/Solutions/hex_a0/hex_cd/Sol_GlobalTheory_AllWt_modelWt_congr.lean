-- Prove2me | solution 1 for GlobalTheory.AllWt.modelWt_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:33:23.696931+00:00
-- url     : https://prove2.me/submissions/67f0e4c7-bc78-4e30-adc3-81e4f4efcffd

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_7f.hex_07.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GlobalBoundRefinements
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SectionInputData
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem
import Theorems.hex_d7.hex_65.Thm_GlobalTheory_AllWt_relab_injective
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_AllWt_relab_conj
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AllWt
open NumberField IsDedekindDomain MeasureTheory Module
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH
  Formalism.L2.Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {r : ℕ}
variable (Xo c) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r)
variable {Xo c U}
namespace GlobalTheory.AllWt
theorem _root_.solution {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (hσ : GoodEmb c σ) (hU : IsUnf U) {G G' : WTZ E}
    (h : exZ Dw G = exZ Dw G') : modelWt U G = modelWt U G' := by
  funext k τ j
  have h2 : G.2 = G'.2 := congrFun h none
  have h1 : ∀ (ρ : E →+* ℂ) (i : ℕ), i < Dw.mult ρ → G.1 (ρ, i) = G'.1 (ρ, i) := fun ρ i hi =>
    congrFun h (some ⟨ρ, ⟨i, hi⟩⟩)
  have hsurj : Function.Surjective (relab (E := E) c σ) := Finite.injective_iff_surjective.1 (relab_injective σ)
  obtain ⟨hp0, hΨ⟩ := hU.2.1 k
  have hr := hU.1
  have hj := j.2
  obtain ⟨ρ, hρ⟩ := hsurj τ.1
  have hρΨ : ρ (H.rt : E) = H.rt0 := by
    by_contra hn
    have h3 : relab c σ (conjEmb ρ) (H.rt : E) = H.rt0 := by
      have hσ0 : σ ⟨H.rt0, c.le (baseKA l).ρ.2⟩ = H.rt0 := hσ
      exact (congrArg σ (Subtype.ext (conj_mem hn))).trans hσ0
    rw [relab_conj, hρ] at h3
    exact conj_not_mem ⟨τ.1, (hΨ _).1 τ.2⟩ h3
  have e1 : Function.invFun (relab c σ) τ.1 = ρ := by
    rw [← hρ]; exact Function.leftInverse_invFun (relab_injective σ) ρ
  have e2 : Function.invFun (relab c σ) (conjEmb τ.1) = conjEmb ρ := by
    rw [← hρ, ← relab_conj]; exact Function.leftInverse_invFun (relab_injective σ) _
  unfold modelWt
  rw [e1, e2, h2]
  split_ifs with hj'
  · rw [h1 ρ _ (by rw [Datum.mult, if_pos hρΨ]; omega)]
  · rw [h1 (conjEmb ρ) _ (by rw [Datum.mult, if_neg (conj_not_mem ⟨ρ, hρΨ⟩)]; omega)]
end GlobalTheory.AllWt
