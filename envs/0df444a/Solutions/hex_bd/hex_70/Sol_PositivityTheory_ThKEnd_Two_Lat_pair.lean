-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Lat.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:18.679191+00:00
-- url     : https://prove2.me/submissions/db5d9b0c-8c97-4499-b7bb-5197ddd575ec

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_74.hex_bc.Thm_PositivityTheory_ThKEnd_Two_fd_fin
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_da.hex_52.Thm_GlobalTheory_FundDomDiscrete_exists_measurable_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
namespace PositivityTheory.ThKEnd.Two
namespace Lat
theorem _root_.solution (L : Lat Γ) : ∃ (μ : Measure G) (𝓕 : Set G), μ.IsHaarMeasure ∧ MeasurableSet 𝓕 ∧
    (∀ x, ∃! γ : Γ, γ • x ∈ 𝓕) ∧ μ 𝓕 = 1 := by
  have := L.cnt
  have := L.disc
  obtain ⟨C, hC, hc⟩ := L.cov
  obtain ⟨𝓕, hm, h⟩ := GlobalTheory.FundDomDiscrete.exists_measurable_section Γ
  let μ : Measure G := Measure.haar
  have h' : IsFundamentalDomain Γ 𝓕 μ := .mk' hm.nullMeasurableSet h
  have h0 := h'.measure_ne_zero (NeZero.ne μ)
  have h1 := (fd_fin hC hc μ h').ne
  exact ⟨(μ 𝓕)⁻¹ • μ, 𝓕, Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0), hm, h,
    by rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩
end Lat
end PositivityTheory.ThKEnd.Two
