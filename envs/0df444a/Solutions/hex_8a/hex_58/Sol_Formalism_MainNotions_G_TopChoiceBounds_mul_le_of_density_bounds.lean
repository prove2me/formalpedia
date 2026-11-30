-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.mul_le_of_density_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:35:25.458263+00:00
-- url     : https://prove2.me/submissions/c115fade-c496-4d22-b54d-6bfab3787356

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
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {Np Cl N c0 a X' p p0 : ℝ} (hCl : 0 < Cl) (hN : 0 ≤ N) (ha : 0 < a) (hX : 0 < X') (hp : 0 < p)
    (hpp : p < p0) (h1 : Np ≤ 40 * Cl * N) (h2 : c0 ≤ 3 * (a / X')) (hc0 : 0 ≤ c0)
    (h3 : 120 * Cl * p0 ≤ X') : Np * c0 ≤ N * (a / p) := by
  have e1 : Np * c0 ≤ (40 * Cl * N) * (3 * (a / X')) := mul_le_mul h1 h2 hc0 (by positivity)
  have e2 : 120 * Cl * (a / X') ≤ a / p := by
    rw [← mul_div_assoc, div_le_div_iff₀ hX hp]
    have h4 : 120 * Cl * p ≤ X' := le_trans (mul_le_mul_of_nonneg_left hpp.le (by positivity)) h3
    have := mul_le_mul_of_nonneg_left h4 ha.le
    linarith
  have e3 := mul_le_mul_of_nonneg_left e2 hN
  linarith
end Formalism.MainNotions.G.TopChoiceBounds
