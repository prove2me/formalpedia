-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bg_vGe_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:14:08.727106+00:00
-- url     : https://prove2.me/submissions/5ef1e39c-88c2-4cb2-983d-36735f71db2a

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
import Theorems.hex_cd.hex_31.Thm_Formalism_MainNotions_G_TopChoiceBounds_bg_scale_mul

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
variable {p : ℕ} (G : GAtP p) {V : Type} [AddCommGroup V] [Module G.Kf V] [Module G.O V] [IsScalarTower G.O G.Kf V]
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution [IsFractionRing G.O G.Kf] (hp : (p : G.O) ≠ 0) (N : Submodule G.O V) (F : V) (g : ℝ) (s : ℕ)
    (h : vGeLat G N F g) : vGeLat G N (((p : G.O) ^ s) • F) (g + s) := by
  obtain ⟨ϖ, hϖ, hF⟩ := h
  refine ⟨ϖ, hϖ, ?_⟩
  have := bg_scale_mul hϖ (p : G.O) hp s _ N hF
  convert this using 3
  unfold vUnit
  rw [add_mul]
  have : (s : ℝ) * ((IsDiscreteValuationRing.addVal G.O (p : G.O)).toNat : ℝ) =
      (((IsDiscreteValuationRing.addVal G.O (p : G.O)).toNat * s : ℕ) : ℝ) := by push_cast; ring
  rw [this, Int.ceil_add_natCast]
end Formalism.MainNotions.G.TopChoiceBounds
