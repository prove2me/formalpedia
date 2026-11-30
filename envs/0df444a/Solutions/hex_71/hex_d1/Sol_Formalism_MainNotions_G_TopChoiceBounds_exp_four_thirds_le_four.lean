-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.exp_four_thirds_le_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:28.832363+00:00
-- url     : https://prove2.me/submissions/83296cf8-8d5e-4600-9ee9-59b8137365cc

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution : Real.exp (4 / 3) ≤ 4 := by
  have h1 : Real.exp (4 / 3) ^ 3 ≤ (4 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have e : ((3 : ℕ) : ℝ) * (4 / 3) = ((4 : ℕ) : ℝ) * 1 := by norm_num
    rw [e, Real.exp_nat_mul]
    have h2 : Real.exp 1 ≤ 2.72 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 4
      _ ≤ 4 ^ 3 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
end Formalism.MainNotions.G.TopChoiceBounds
