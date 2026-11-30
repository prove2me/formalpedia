-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bc_enum_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:05.864071+00:00
-- url     : https://prove2.me/submissions/347febbd-50fc-4473-9060-80c9f991a4c8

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
theorem _root_.solution {T : Finset ℕ} {r u s : ℕ} {f g : Fin (3 * r) → ℕ} (hf : Enum T r u s f)
    (hg : Enum T r u s g) : f = g := by
  have hc : (T ∩ Finset.Ico (s * ((6 * r + 1) * u)) ((s + 1) * ((6 * r + 1) * u))).card = 3 * r := by
    rw [hf.2, Finset.card_image_of_injective _ hf.1.injective, Finset.card_univ, Fintype.card_fin]
  rw [Finset.orderEmbOfFin_unique hc (fun x => by rw [hf.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hf.1,
    Finset.orderEmbOfFin_unique hc (fun x => by rw [hg.2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)) hg.1]
end Formalism.MainNotions.G.TopChoiceBounds
