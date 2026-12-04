-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData.ofSingleBlowup_ideal_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:44:28.284492+00:00
-- url     : https://prove2.me/submissions/4d2ea720-9463-4e89-b53f-ba06af067a8a

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_e7.hex_c8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_SingleBlowup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {Z : X.IdealSheafData}
  (hsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p)) (hsnc : HasStrictNormalCrossingsWith p Z E)
  (hord : (Z.support : Set ↥X) ⊆ orderAtLeastLocus I m)
  (hdiv : ∃ B : (Blowup.blowup Z).IdealSheafData,
    (Z.comap (Blowup.blowup.proj Z)) ^ m * B = I.comap (Blowup.blowup.proj Z))
namespace FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
theorem _root_.solution :
    (ofSingleBlowup p I m E Z hsm hsnc hord hdiv).ideal 1 =
      residualByPow (I.comap (Blowup.blowup.proj Z)) (Z.comap (Blowup.blowup.proj Z)) m := rfl
end FunctorialResolution.EmbeddedResolution.MarkedBlowupSequenceData
