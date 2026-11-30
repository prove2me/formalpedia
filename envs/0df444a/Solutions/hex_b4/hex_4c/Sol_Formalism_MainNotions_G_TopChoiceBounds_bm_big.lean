-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bm_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:39:27.992918+00:00
-- url     : https://prove2.me/submissions/a7f6e6c6-4984-45dc-9bad-ec0dc427d774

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (heps : 0 < eps) (Cb : ℝ) (hCb : 0 ≤ Cb) {x : ℝ} (hx0 : 0 < x)
    (hxc : (16 * Cb + 1) ^ (3 / (2 * eps)) ≤ x) : 16 * Cb * x ^ (eps / 3) ≤ x ^ eps := by
  have hb : (0 : ℝ) < 16 * Cb + 1 := by linarith
  have h1 : 16 * Cb + 1 ≤ x ^ (2 * eps / 3) := by
    calc 16 * Cb + 1 = ((16 * Cb + 1) ^ (3 / (2 * eps))) ^ (2 * eps / 3) := by
          rw [← Real.rpow_mul hb.le]
          have : 3 / (2 * eps) * (2 * eps / 3) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ x ^ (2 * eps / 3) := Real.rpow_le_rpow (by positivity) hxc (by positivity)
  have h2 : x ^ eps = x ^ (2 * eps / 3) * x ^ (eps / 3) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx0.le _)
end Formalism.MainNotions.G.TopChoiceBounds
