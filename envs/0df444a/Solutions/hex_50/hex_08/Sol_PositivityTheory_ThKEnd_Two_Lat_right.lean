-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Lat.right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:34:42.451711+00:00
-- url     : https://prove2.me/submissions/f0100cca-c0b2-453a-bd31-396e854914fa

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_74.hex_bc.Thm_PositivityTheory_ThKEnd_Two_fd_fin
import Theorems.hex_45.hex_b5.Thm_PositivityTheory_ThKEnd_Two_right_of_fd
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
theorem _root_.solution (L : Lat Γ) (μ : Measure G) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have := L.cnt
  have := L.disc
  obtain ⟨C, hC, hc⟩ := L.cov
  obtain ⟨𝓕, hm, h⟩ := GlobalTheory.FundDomDiscrete.exists_measurable_section Γ
  have h' : IsFundamentalDomain Γ 𝓕 μ := .mk' hm.nullMeasurableSet h
  exact right_of_fd μ hm h' (fd_fin hC hc μ h')
end Lat
end PositivityTheory.ThKEnd.Two
