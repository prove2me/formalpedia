-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.left_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:21:15.376801+00:00
-- url     : https://prove2.me/submissions/1b9a4815-a189-4175-844c-b669325d3fad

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
variable {S : Scheme.{0}} {x : Spec (CommRingCat.of R) ⟶ S} {x' : Spec (CommRingCat.of R') ⟶ S}
variable {G : Over S} [GrpObj G]
omit [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution (φ : R →+* R') (h : Spec.map (CommRingCat.ofHom φ) ≫ x = x') (w : epsAt x' ⟶ G)
    (v : epsAt x ⟶ G) :
    w.left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ v.left ↔ w = epsBase φ h ≫ v :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => congrArg (fun q => q.left) h⟩
end GlobalTheory.CompanionTheory.Ar.LieTangent
