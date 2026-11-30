-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Ba_hyp_4686155a02ac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:26.356968+00:00
-- url     : https://prove2.me/submissions/0d6b26f2-d79f-4e8e-a42a-6f5b6b521323

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Theorems.hex_17.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_sameGeneric_symm_775cd9f7d5b0
import Theorems.hex_04.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_pt_model_b42d523b4374
import Theorems.hex_c8.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_sameGeneric_cE_9dd083364206


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
namespace Ba
theorem _root_.solution :
    IsModelOver O (mcIdeal O (ptCoord (Ω := FractionRing O))) 0 ∧
      SameGeneric O (ptCoord (Ω := FractionRing O)) (stdE O (ptCoord (Ω := FractionRing O))) (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) ∧
      SameGeneric O (ptCoord (Ω := FractionRing O)) (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O)) (stdE O (ptCoord (Ω := FractionRing O))) :=
  ⟨pt_model O, sameGeneric_cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_ne_zero O) (unif_frac_ne O),
    sameGeneric_symm O (sameGeneric_cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_ne_zero O) (unif_frac_ne O))⟩
end Ba
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
