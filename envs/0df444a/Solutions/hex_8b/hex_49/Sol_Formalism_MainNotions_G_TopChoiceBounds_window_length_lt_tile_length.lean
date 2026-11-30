-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.window_length_lt_tile_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:58.239611+00:00
-- url     : https://prove2.me/submissions/efc87f10-580f-48f3-b4d4-7d5dee8cd7b3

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
import Theorems.hex_c8.hex_9b.Thm_Formalism_MainNotions_G_TopChoiceBounds_window_length_le_ceil_at_scale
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hI : CornerGLContinuity.EstimatedPrimesExceedScale D L) (hK : SizeK L)
    (hx : ((2 * ⌈620 / L.sc.ez⌉₊ : ℕ) : ℝ) + 1 ≤ L.sc.x ^ (L.sc.eps / 8)) :
    L2 D L.sc < goodU L.sc.delta1 := by
  have h1 := window_length_le_ceil_at_scale L hI hK
  have hx0 : 0 < L.sc.x := lt_trans one_pos L.sc.one_lt_alt
  unfold goodU
  rw [Nat.lt_ceil]
  have h2 : 1 / L.sc.delta1 = L.sc.x ^ (L.sc.eps / 8) := by
    unfold Scale.delta1
    rw [Real.rpow_neg hx0.le, one_div, inv_inv]
  rw [h2]
  have h3 : (L2 D L.sc : ℝ) ≤ ((2 * ⌈620 / L.sc.ez⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
