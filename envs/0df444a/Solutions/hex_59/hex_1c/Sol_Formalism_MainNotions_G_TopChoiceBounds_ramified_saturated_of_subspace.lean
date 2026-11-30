-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.ramified_saturated_of_subspace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:35:10.988795+00:00
-- url     : https://prove2.me/submissions/e5d40d20-7b86-4c53-a8b6-6dbd8af80d7f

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
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution {D : D7} (c : LatCmp D) (Y : LatInst D) (h : c.VramDef Y) : CornerGLContinuity.RamifiedPartSaturated D Y := by
  intro u w hg
  refine ⟨inf_le_left, fun a x hx ha hax => ⟨hx, ?_⟩⟩
  have hfr : IsFractionRing (D.gat u w hg).O (D.gat u w hg).Kf :=
    ((D.gat u w hg).P.setting (Y.vOf u w hg 0)).frac_O
  have hmem : ∀ z : (D.gat u w hg).Fn, z ∈ Y.Vram u w hg ↔
      z ∈ Submodule.span (D.gat u w hg).Kf (c.cmp u w hg '' ((D.fm u).ramSub : Set ((D.fm u).lat 0).V)) := by
    intro z
    rw [← SetLike.mem_coe, h u w hg, SetLike.mem_coe]
  have h1 := (hmem _).1 hax.2
  apply (hmem x).2
  have ha' : algebraMap (D.gat u w hg).O (D.gat u w hg).Kf a ≠ 0 := by
    intro h0
    exact ha ((IsFractionRing.injective (D.gat u w hg).O (D.gat u w hg).Kf) (by rw [h0, map_zero]))
  have hx' : x = (algebraMap (D.gat u w hg).O (D.gat u w hg).Kf a)⁻¹ • (a • x) := by
    rw [← algebraMap_smul (D.gat u w hg).Kf a x, smul_smul, inv_mul_cancel₀ ha', one_smul]
  rw [hx']
  exact Submodule.smul_mem _ _ h1
end Formalism.MainNotions.G.TopChoiceBounds
