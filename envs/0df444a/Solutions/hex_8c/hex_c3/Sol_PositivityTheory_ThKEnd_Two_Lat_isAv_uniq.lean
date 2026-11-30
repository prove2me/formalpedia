-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.Lat.isAv_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:29:38.915102+00:00
-- url     : https://prove2.me/submissions/7215977e-273d-4898-9538-f406e80c240d

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_bd.hex_70.Thm_PositivityTheory_ThKEnd_Two_Lat_pair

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
variable {H : Type} [Group H] {ι : G →* H} {f c c' : H → ℂ}
namespace PositivityTheory.ThKEnd.Two
namespace Lat
theorem _root_.solution (L : Lat Γ) {ι : G → H} (h : IsAv Γ ι f c) (h' : IsAv Γ ι f c') : c = c' := by
  have := L.cnt
  obtain ⟨μ, 𝓕, h1, h2, h3, h4⟩ := L.pair
  funext x
  rw [h μ 𝓕 h1 (.mk' h2.nullMeasurableSet h3) h4, h' μ 𝓕 h1 (.mk' h2.nullMeasurableSet h3) h4]
end Lat
end PositivityTheory.ThKEnd.Two
