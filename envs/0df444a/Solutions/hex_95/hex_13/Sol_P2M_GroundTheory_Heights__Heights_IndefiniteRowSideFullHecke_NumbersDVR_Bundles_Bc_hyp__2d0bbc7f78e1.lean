-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_Bc_hyp__2d0bbc7f78e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:13.753559+00:00
-- url     : https://prove2.me/submissions/5097b981-2932-4449-bdcf-408370f049e0

import Mathlib
import Definitions.hex_78.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InstFintypeSumElim
import Definitions.hex_31.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ScaledRankOneLeStandardRankOne
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Theorems.hex_84.hex_97.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_bc_pt_eq_7dda75eedbd6
import Theorems.hex_0f.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_NumbersDVR_Bundles_isPullBC_frame_self_2ef26e93f100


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
namespace Bc
theorem _root_.solution :
    IsModelOver O (mcIdeal O (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O))
        (noCoord (Ω := FractionRing O)))) 0 ∧
      IsBaseChange (FractionRing O) (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap ∧
      IsPullBC O (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O))
        (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap (stdE O (ptCoord (Ω := FractionRing O)))
        (frameBundle O (mseg (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O)))) (Pi.basisFun (FractionRing O) (Fin 2))) ∧
      IsPullBC O (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O))
        (LinearEquiv.refl (FractionRing O) (Fin 2 → FractionRing O)).toLinearMap
        (cE O (ptCoord (Ω := FractionRing O)) (unif O) (unif_frac_ne O))
        (frameBundle O (mseg (bcCoord (Ω₁ := FractionRing O) (ptCoord (Ω := FractionRing O)) (noCoord (Ω := FractionRing O)))) (bPi _ (unif_frac_ne O))) := by
  refine ⟨?_, IsBaseChange.ofEquiv _, isPullBC_frame_self O ptCoord_eq bc_pt_eq _,
    isPullBC_frame_self O ptCoord_eq bc_pt_eq _⟩
  rw [mcIdeal_of_one (frac_inj O) join_sub bc_pt_eq]
  exact isModelOver_bot O join_ne 0 (by rw [card_sigma_of_point join_sub join_ne]; simp)
end Bc
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
