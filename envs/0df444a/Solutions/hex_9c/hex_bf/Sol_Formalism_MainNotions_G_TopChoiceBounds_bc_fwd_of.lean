-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_fwd_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:51:27.692519+00:00
-- url     : https://prove2.me/submissions/704b0286-6edf-443c-be21-6e837ca110f3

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
import Theorems.hex_5b.hex_a0.Thm_Formalism_MainNotions_G_TopChoiceBounds_mod_eq_sub_of_lt_two_mul_alt
import Theorems.hex_8c.hex_25.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_le
import Theorems.hex_b9.hex_6a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_fwd_gt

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {n a b d : ℕ} (ha : a < n) (_hb : b < n) (hd : d < n) (h : (a + d) % n = b) : fwd n a b = d := by
  by_cases hc : a + d < n
  · rw [Nat.mod_eq_of_lt hc] at h
    subst h
    rw [bc_fwd_le hc (by omega)]
    omega
  · rw [mod_eq_sub_of_lt_two_mul_alt (by omega) (by omega)] at h
    subst h
    rw [bc_fwd_gt ha (by omega)]
    omega
end Formalism.MainNotions.G.TopChoiceBounds
