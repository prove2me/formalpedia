-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.density_sum_le_two_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:25.477948+00:00
-- url     : https://prove2.me/submissions/6bf02112-63d5-4018-8c44-ebad825a7dfb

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
import Theorems.hex_82.hex_c4.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_div_le_div_of_le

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
theorem _root_.solution {N1 a p La k : ℝ} (ha : 0 < a) (hp : 0 < p) (hk : 0 < k) (h1 : N1 ≤ p) (h2 : N1 * La ≤ k) :
    N1 * (a / p ^ 2 + La * a / (p * k)) ≤ 2 * (a / p) := by
  have e1 : N1 * (a / p ^ 2) ≤ a / p := by
    have : N1 * (a / p ^ 2) = (N1 / p) * (a / p) := by field_simp
    rw [this]
    have h3 : N1 / p ≤ 1 := (div_le_one hp).2 h1
    have h4 : 0 ≤ a / p := by positivity
    nlinarith
  have e2 : N1 * (La * a / (p * k)) ≤ a / p := by
    have : N1 * (La * a / (p * k)) = (N1 * La) * a / (p * k) := by ring
    rw [this]
    exact mul_div_le_div_of_le ha hp hk h2
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
