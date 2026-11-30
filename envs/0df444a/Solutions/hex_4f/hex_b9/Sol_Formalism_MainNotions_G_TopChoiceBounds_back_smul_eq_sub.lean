-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.back_smul_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:58.290269+00:00
-- url     : https://prove2.me/submissions/609041d1-ea6c-4d9c-b8f6-ae87fb404a33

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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (h t0 : HH D) {y d : ℕ} (hd : d ≤ addOrderOf h) :
    t0 + ((y + addOrderOf h - d) % addOrderOf h) • h = t0 + y • h - d • h := by
  rw [mod_addOrderOf_nsmul, eq_sub_iff_add_eq, add_assoc, ← add_nsmul]
  have : y + addOrderOf h - d + d = y + addOrderOf h := by omega
  rw [this, add_nsmul, addOrderOf_nsmul_eq_zero, add_zero]
end Formalism.MainNotions.G.TopChoiceBounds
