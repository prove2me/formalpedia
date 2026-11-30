-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_band_ratio_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:23:50.444522+00:00
-- url     : https://prove2.me/submissions/061c0cf7-a1f6-4033-a20c-ffb05154dfeb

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
import Theorems.hex_7a.hex_a7.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_pos
import Theorems.hex_2e.hex_55.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_eps_lt
import Theorems.hex_3f.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_const_le_rpow_eventually
import Theorems.hex_f3.hex_2b.Thm_Formalism_MainNotions_G_TopChoiceBounds_band_sum_statement_at_scale
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_G_TopChoiceBounds_lambda_nonneg
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_0f.hex_57.Thm_Formalism_MainNotions_G_rho_le_rhoB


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : CornerGLContinuity.FamilyOrdersLargePrimeBound Fm := by
  rintro _ ⟨xN, hN⟩
  have he := family_eps_pos Fm
  have he2 := family_eps_lt Fm
  have ev := ((const_le_rpow_eventually 12 (1 - 2 * eps / 3) (by linarith)).and (Filter.eventually_ge_atTop 2)).and
    (Filter.eventually_gt_atTop Fm.x1)
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max x0 xN, fun x hx i => ?_⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hx0 x (le_trans (le_max_left _ _) hx)
  have hLx := Fm.L_x x i a3
  have hLe := Fm.L_eps x i
  apply band_sum_statement_at_scale (Fm.L x i) Fm.GK _ _ (Fm.sizes x a3 i).2.2.1
  · rw [hLx]; exact a2
  · rw [hLx, hLe]; exact a1
  · exact rho_le_rhoB _ _ _ Fm.GK_nonneg.2.1 (lambda_nonneg _ Fm.GK_nonneg _) (hN x (le_trans (le_max_right _ _) hx) i)
  · rw [hLx]; exact Fm.rho_le x a3 i
end Formalism.MainNotions.G.TopChoiceBounds
