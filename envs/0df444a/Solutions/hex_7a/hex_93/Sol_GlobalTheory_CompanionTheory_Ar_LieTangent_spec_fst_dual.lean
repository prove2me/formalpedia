-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.spec_fst_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:17:44.980901+00:00
-- url     : https://prove2.me/submissions/e7d3effb-a1d8-49bd-a37e-dd54cbb52d17

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution (φ : R →+* R') :
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R' R' R').toRingHom) ≫
        Spec.map (CommRingCat.ofHom (dualMap φ)) =
      Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom) := by
  rw [spec_comp, spec_comp]
  congr 2
  refine RingHom.ext fun a => ?_
  exact dualMap_fst φ a
end GlobalTheory.CompanionTheory.Ar.LieTangent
