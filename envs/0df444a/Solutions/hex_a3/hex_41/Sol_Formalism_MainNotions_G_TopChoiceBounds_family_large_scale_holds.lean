-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_large_scale_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:33.162348+00:00
-- url     : https://prove2.me/submissions/6fd116e6-1edd-49e6-9779-8010e91379dc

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, CornerGLContinuity.LargeScaleSmallness (Fm.D x i) (Fm.L x i) := by
  obtain ⟨i0⟩ := Fm.Ix_zero
  have heps : 0 < eps := by
    have := (Fm.L 0 i0).sc.eps_pos
    rwa [Fm.L_eps] at this
  refine ⟨max (Fm.x1 + 1) ((2 : ℝ) ^ (1 / eps)), fun x hx i => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_left _ _) hx
    linarith
  have hx2 : (2 : ℝ) ^ (1 / eps) ≤ x := le_trans (le_max_right _ _) hx
  refine ⟨le_trans (by norm_num) (Fm.D x i).R.two_le_m, ?_⟩
  rw [Fm.L_x x i hx1, Fm.L_eps]
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx2
  have h2 : (2 : ℝ) ≤ x ^ eps := by
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / eps)) ^ eps := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ heps.ne', Real.rpow_one]
      _ ≤ x ^ eps := Real.rpow_le_rpow (by positivity) hx2 heps.le
  rw [Real.rpow_neg hx0.le, one_div]
  exact inv_anti₀ (by norm_num) h2
end Formalism.MainNotions.G.TopChoiceBounds
