-- Prove2me | solution 1 for PositivityTheory.HtPt.Cb.series_in_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:15:29.047283+00:00
-- url     : https://prove2.me/submissions/bc3873f9-4cd9-48e5-9cf9-9b0d4bf9dec5

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_15.hex_a6.Thm_PositivityTheory_HtPt_Cb_exists_scl
import Theorems.hex_14.hex_1c.Thm_PositivityTheory_HtPt_Cb_ev_pow_one_eq
import Theorems.hex_4a.hex_e2.Thm_PositivityTheory_HtPt_Cb_ev_pow_two_eq
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
namespace PositivityTheory.HtPt.Cb
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ), (∀ f : PS R 1 d, (∀ j, pderiv R ((0 : Fin 1), j) f = 0) → ∃ g : PS R 1 d, f = ev (n := 1) ![ptPow R d p 0] g) ∧ ∀ f : PS R 2 d, (∀ j, pderiv R ((0 : Fin 2), j) f = 0) → ∃ g : PS R 2 d, f = ev (n := 2) ![ptPow R d p 0, pt R d 1] g := by
  intro R _ p _ _ d
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · simp only [ev_pow_one_eq]
    exact exists_scl p (fun s : Fin 1 × Fin d => s.1 = 0) f fun ⟨s, t⟩ h => by
      obtain rfl : s = 0 := h
      exact hf t
  · simp only [ev_pow_two_eq]
    exact exists_scl p (fun s : Fin 2 × Fin d => s.1 = 0) f fun ⟨s, t⟩ h => by
      obtain rfl : s = 0 := h
      exact hf t
end PositivityTheory.HtPt.Cb
