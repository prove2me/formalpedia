-- Prove2me | solution 1 for FunctorialResolution.Blowup.chartSectionsIso_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T12:56:31.279507+00:00
-- url     : https://prove2.me/submissions/9730073f-1538-4b09-bf62-ade9afb760ac

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
variable {R : Type u} [CommRing R]
namespace FunctorialResolution.Blowup
theorem _root_.solution (I : Ideal R) (a : ↥I) :
    (chartSectionsIso I a).hom =
      (Scheme.ΓSpecIso
          (CommRingCat.of
            (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I a)))).inv ≫
        ((affineBlowupChart I a).appIso ⊤).inv := rfl
end FunctorialResolution.Blowup
