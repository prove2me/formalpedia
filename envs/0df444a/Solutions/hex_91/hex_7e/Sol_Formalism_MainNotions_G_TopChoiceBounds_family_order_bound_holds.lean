-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_order_bound_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:25.53244+00:00
-- url     : https://prove2.me/submissions/141fa717-882c-4c51-a755-bb381ccf9a15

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
import Theorems.hex_34.hex_c7.Thm_Formalism_MainNotions_G_TopChoiceBounds_order_statement_at_scale
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_57.hex_e1.Thm_Formalism_MainNotions_G_TopChoiceBounds_mul_log_le_rpow_eventually_alt
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ : ℝ) : CornerGLContinuity.FamilyOrdersSmallPrimeBound Fm C₄ := by
  intro h4
  have he := family_eps_pos Fm
  have ev := ((mul_log_le_rpow_eventually_alt 8 (eps / 3) (by positivity)).and (const_le_rpow_eventually (4 * |C₄|) (19 * eps / 300) (by positivity))).and
    (Filter.eventually_gt_atTop Fm.x1)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨x0, fun x hx i => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hx0 x hx
  apply order_statement_at_scale (Fm.L x i) C₄ (h4 x i) (Fm.sizes x a3 i).1
  · rw [Fm.L_x x i a3, Fm.L_eps]; exact a1
  · rw [Fm.L_x x i a3, Fm.L_eps]; exact a2
end Formalism.MainNotions.G.TopChoiceBounds
