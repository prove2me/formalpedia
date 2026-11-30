-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bt_real_tII
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:35:02.80315+00:00
-- url     : https://prove2.me/submissions/7e6096de-0e72-43d9-b2b1-5edb675b90e1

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
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_0a.hex_72.Thm_Formalism_GrowthSums_KapPrime_u2
import Theorems.hex_98.hex_20.Thm_Formalism_GrowthSums_KapPrime_u3
import Theorems.hex_ef.hex_ca.Thm_Formalism_GrowthSums_KapPrime_u4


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
theorem _root_.solution {tII r N u1 u2 u3 u4 n' c B : ℝ} (h0 : 0 ≤ tII) (hr : 0 ≤ r) (hN : 0 ≤ N)
    (h1 : u1 ≤ B) (h2 : u2 ≤ B) (h3 : u3 ≤ 3 * B) (h4 : u4 ≤ B) (h5 : n' * c ≤ N * B) :
    tII * r * N * (u1 + u2 + u3 + u4) + 2 * r * n' * c ≤ (6 * tII * r + 2 * r) * (N * B) := by
  have hb : u1 + u2 + u3 + u4 ≤ 6 * B := by linarith
  have hc : tII * r * N * (u1 + u2 + u3 + u4) ≤ tII * r * N * (6 * B) :=
    mul_le_mul_of_nonneg_left hb (mul_nonneg (mul_nonneg h0 hr) hN)
  have hd : 2 * r * (n' * c) ≤ 2 * r * (N * B) := mul_le_mul_of_nonneg_left h5 (by linarith)
  nlinarith
end Formalism.MainNotions.G.TopChoiceBounds
