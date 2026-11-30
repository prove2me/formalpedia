-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.symbol_space_orbit_of_master
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:36.910988+00:00
-- url     : https://prove2.me/submissions/6766f843-186a-4378-b826-3754fe89c37f

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (D : D7) (h : Formalism.MainNotions.CornerGLContinuity.OrbitPositionsAndSizeBounds D) : Formalism.MainNotions.SelectionLemmas.PathPairCorrespondence D := by
  intro n' _ TT r L₁ L₂ u M₀ G' N₁ hn hr hL hLu hG h3 hg
  obtain ⟨_, _, _, _, _, hF⟩ := h.1 n' TT r L₁ L₂ u M₀ G' N₁ (by omega) ⟨hL, hLu, hG, h3, hg⟩
  obtain ⟨F, hTT, hV, c1, c2, _, _, _⟩ := hF hn hr
  exact ⟨F, hTT, hV, c1, c2⟩
end Formalism.MainNotions.G.TopChoiceBounds
