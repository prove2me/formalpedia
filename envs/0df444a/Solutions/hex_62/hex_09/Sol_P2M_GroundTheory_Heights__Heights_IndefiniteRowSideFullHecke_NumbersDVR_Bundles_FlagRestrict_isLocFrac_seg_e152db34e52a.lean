-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_isLocFrac_seg_e152db34e52a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:50.262411+00:00
-- url     : https://prove2.me/submissions/4c90f898-dcd0-4006-b9f0-ba2fee4b2b78

import Mathlib
import Definitions.hex_72.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsLocFrac
import Definitions.hex_a2.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinFullFlagRestrictLoc
import Theorems.hex_63.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_isMultiHomog_segForm_1e951ae5e14c
import Theorems.hex_6f.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_FlagRestrict_red_segForm_notMem_dab772b9c6fa

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {Ω : Type*} [Field Ω] [Algebra O Ω]
variable {x : (Σ k, ι k) → Ω} {Q : Ideal (MRingOver (kap O) ι)} [Q.IsPrime]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
theorem _root_.solution {s : ∀ k, ι k} (hs : mseg (genPt (kap O) Q) s ≠ 0) (t : ∀ k, ι k) :
    IsLocFrac O Q (segForm t) (segForm s) :=
  ⟨fun _ => 1, isMultiHomog_segForm t, isMultiHomog_segForm s, red_segForm_notMem hs⟩
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.FlagRestrict
