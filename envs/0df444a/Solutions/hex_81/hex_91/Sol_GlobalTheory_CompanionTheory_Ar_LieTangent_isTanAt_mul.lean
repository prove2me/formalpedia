-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.isTanAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:38:30.417413+00:00
-- url     : https://prove2.me/submissions/b2ec8c28-0e1e-4710-8df9-a655ef9e9427

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_09.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isTanAt_iff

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
namespace GlobalTheory.CompanionTheory.Ar.LieTangent
theorem _root_.solution {v v' : epsAt x ⟶ G} (h : IsTanAt G x v) (h' : IsTanAt G x v') : IsTanAt G x (v * v') := by
  rw [isTanAt_iff] at *
  rw [comp_mul, h, h', _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.LieTangent
