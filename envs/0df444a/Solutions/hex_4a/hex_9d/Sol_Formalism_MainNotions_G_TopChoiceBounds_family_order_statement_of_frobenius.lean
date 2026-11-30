-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.family_order_statement_of_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:20.37014+00:00
-- url     : https://prove2.me/submissions/e20ad1d4-cd72-4515-b06f-fe3f73ce6367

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
import Theorems.hex_33.hex_6f.Thm_Formalism_MainNotions_G_TopChoiceBounds_order_statement_of_odd_primes
import Theorems.hex_91.hex_7e.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_order_bound_holds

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ : ℝ) (h4 : CornerGLContinuity.FamilyGlobalOrderEstimate Fm C₄)
    (hF : ∀ x (i : Fm.Ix x), CornerGLContinuity.FrobeniusClassCompatibility (Fm.D x i)) :
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, AuxBlock8.adm3 (Fm.D x i) (Fm.L x i) := by
  obtain ⟨x0, h⟩ := family_order_bound_holds Fm C₄ h4
  exact ⟨x0, fun x hx i => order_statement_of_odd_primes (h x hx i) (hF x i)⟩
end Formalism.MainNotions.G.TopChoiceBounds
