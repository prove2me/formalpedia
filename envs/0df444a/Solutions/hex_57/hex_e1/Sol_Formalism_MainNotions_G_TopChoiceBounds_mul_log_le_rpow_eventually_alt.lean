-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.mul_log_le_rpow_eventually_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:16:44.259352+00:00
-- url     : https://prove2.me/submissions/d3e41136-930a-415c-9189-6c5864297a27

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (c r : ℝ) (hr : 0 < r) : ∀ᶠ x : ℝ in Filter.atTop, c * Real.log x ≤ x ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (c := 1 / (|c| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_gt_atTop 1] with x hx hx1
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hp : 0 < x ^ r := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg hp.le] at hx
  have h1 : (|c| + 1) * Real.log x ≤ x ^ r := by
    have h0 : (0 : ℝ) < |c| + 1 := by positivity
    calc (|c| + 1) * Real.log x ≤ (|c| + 1) * (1 / (|c| + 1) * x ^ r) := by gcongr
      _ = x ^ r := by field_simp
  have h2 : c * Real.log x ≤ (|c| + 1) * Real.log x := by
    apply mul_le_mul_of_nonneg_right _ hl.le
    linarith [le_abs_self c]
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
