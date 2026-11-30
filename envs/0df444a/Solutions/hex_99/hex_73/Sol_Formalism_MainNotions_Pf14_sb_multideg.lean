-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.sb_multideg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:36:46.28056+00:00
-- url     : https://prove2.me/submissions/5f244a38-77d9-4f1b-bbee-75ee91b4336d

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
import Theorems.hex_81.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hasMultideg_iff_weighted_homog
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_component_substitute_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.Pf14
theorem _root_.solution {F : PP} {d : Fin n' → ℕ} (h : HasMultideg F d) : HasMultideg (X.sb F) d := by
  rw [hasMultideg_iff_weighted_homog] at h ⊢
  have := weighted_component_substitute_comm X.S.w r X.g d F
  rw [h.weightedHomogeneousComponent_same] at this
  unfold Ctx.sb
  rw [← this]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
end Formalism.MainNotions.Pf14
