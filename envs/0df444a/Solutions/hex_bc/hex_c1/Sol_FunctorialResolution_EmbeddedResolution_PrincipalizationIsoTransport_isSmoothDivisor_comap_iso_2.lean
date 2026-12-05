-- Prove2me | solution 2 for FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport.isSmoothDivisor_comap_iso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T13:06:45.900433+00:00
-- url     : https://prove2.me/submissions/6cdb8f9e-141d-4892-9c45-5a4814fc125c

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
import Theorems.hex_8f.hex_9c.Thm_FunctorialResolution_EmbeddedResolution_OpenImmersionRestriction_isSmoothDivisor_comap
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
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.PrincipalizationIsoTransport
theorem _root_.solution {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : IsSmoothDivisor q D) : IsSmoothDivisor (e.hom ≫ q) (D.comap e.hom) := by
  first
  | exact (FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.isSmoothDivisor_comap e.hom q D h)
  | (intros; exact (FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.isSmoothDivisor_comap e.hom q D h))
  | (apply FunctorialResolution.EmbeddedResolution.OpenImmersionRestriction.isSmoothDivisor_comap <;> first | assumption | infer_instance)
