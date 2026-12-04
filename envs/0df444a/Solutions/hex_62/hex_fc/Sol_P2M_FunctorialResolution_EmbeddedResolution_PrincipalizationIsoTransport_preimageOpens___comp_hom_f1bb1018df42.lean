-- Prove2me | solution 1 for P2M_FunctorialResolution_EmbeddedResolution_PrincipalizationIsoTransport_preimageOpens___comp_hom_f1bb1018df42
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:13:41.460684+00:00
-- url     : https://prove2.me/submissions/9ae58ac0-440a-41a1-9a14-004aecf7dfe1

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_76.hex_09.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_InvarianceUnderIsomorphism
import Definitions.hex_4b.hex_ef.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_PrincipalizationCertificate
import Definitions.hex_4c.hex_d1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IsoInvariance
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_29.hex_13.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ComapSubschemeIso
import Theorems.hex_8f.hex_97.Thm_FunctorialResolution_EmbeddedResolution_preimageOpensIso_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.preimageOpensIso_hom



set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
namespace FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
theorem _root_.solution {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (preimageOpens e U).ι ≫ e.hom = (preimageOpensIso e U).hom ≫ U.ι := by
  rw [preimageOpensIso_hom, Scheme.Hom.resLE_comp_ι]
end FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
