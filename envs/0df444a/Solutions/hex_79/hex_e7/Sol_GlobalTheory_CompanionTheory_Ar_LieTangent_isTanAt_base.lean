-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.isTanAt_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:25:34.500739+00:00
-- url     : https://prove2.me/submissions/868476bc-4d8d-4a51-abb6-3735d19d7137

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_7a.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_spec_fst_dual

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
theorem _root_.solution (φ : R →+* R') (hφ : Spec.map (CommRingCat.ofHom φ) ≫ x = x') {v : epsAt x ⟶ G}
    (h : IsTanAt G x v) : IsTanAt G x' (epsBase φ hφ ≫ v) := by
  change _ ≫ Spec.map _ ≫ v.left = _
  rw [← Category.assoc, spec_fst_dual, Category.assoc, h]
  exact congrArg (·.left)
    (comp_one (M := G) (Over.homMk (Spec.map (CommRingCat.ofHom φ)) hφ : Over.mk x' ⟶ Over.mk x))
end GlobalTheory.CompanionTheory.Ar.LieTangent
