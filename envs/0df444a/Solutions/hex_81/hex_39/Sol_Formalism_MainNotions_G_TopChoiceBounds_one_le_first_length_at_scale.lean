-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.one_le_first_length_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:38.508931+00:00
-- url     : https://prove2.me/submissions/6b716143-8c3b-4439-a1b8-64d3af3663e3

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
theorem _root_.solution (D : D7) (s : Scale) {p : ℕ} (hp : (1 : ℝ) < p) (hk : (1 : ℝ) ≤ D.R.k) : 1 ≤ L1 D s p := by
  unfold L1
  rw [Nat.one_le_ceil_iff]
  apply Real.logb_pos hp
  have h1 : 1 < s.x ^ Scale.A := Real.one_lt_rpow s.one_lt_alt (by unfold Scale.A; norm_num)
  have h2 : 1 < (D.R.k : ℝ) * s.x ^ Scale.A := by nlinarith
  exact one_lt_pow₀ h2 (by norm_num)
end Formalism.MainNotions.G.TopChoiceBounds
