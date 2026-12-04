-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.restrictIdeal_strictTransform_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:09.003451+00:00
-- url     : https://prove2.me/submissions/d89f54da-f54d-485b-be7f-3222247a511c

import Mathlib
import Definitions.hex_83.hex_52.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupCoproduct
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_cb.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_AlgebraicPreliminaries_ClopenSubscheme
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_7a.hex_03.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientCenterImage
import Definitions.hex_bb.hex_e2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ClopenStrictTransform
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_24.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_strictTransform
import Theorems.hex_c4.hex_06.Thm_P2M_FunctorialResolution_EmbeddedResolution_strictTransform_comp___72da84b15d75


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {Y Y₁ : Scheme.{u}} [IsLocallyNoetherian Y₁]
    (f : Y₁ ⟶ Y) (Z : Y.IdealSheafData) (W : Y.Opens) (A B : Y.IdealSheafData)
    (h : restrictIdeal A W = restrictIdeal B W) :
    restrictIdeal (Blowup.strictTransform f Z A) (f ⁻¹ᵁ W)
      = restrictIdeal (Blowup.strictTransform f Z B) (f ⁻¹ᵁ W) := by
  have hcomp : Scheme.Opens.ι (f ⁻¹ᵁ W) ≫ f = (f ∣_ W) ≫ Scheme.Opens.ι W :=
    (morphismRestrict_ι f W).symm
  have hA : restrictIdeal (Blowup.strictTransform f Z A) (f ⁻¹ᵁ W)
      = Blowup.strictTransform (f ∣_ W) (restrictIdeal Z W) (restrictIdeal A W) := by
    rw [restrictIdeal_strictTransform f Z A (f ⁻¹ᵁ W), hcomp,
      strictTransform_comp_ι W (f ∣_ W) Z A]
  have hB : restrictIdeal (Blowup.strictTransform f Z B) (f ⁻¹ᵁ W)
      = Blowup.strictTransform (f ∣_ W) (restrictIdeal Z W) (restrictIdeal B W) := by
    rw [restrictIdeal_strictTransform f Z B (f ⁻¹ᵁ W), hcomp,
      strictTransform_comp_ι W (f ∣_ W) Z B]
  rw [hA, hB, h]
end FunctorialResolution.EmbeddedResolution
