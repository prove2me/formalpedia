-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTangent.tan_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:34:44.982426+00:00
-- url     : https://prove2.me/submissions/3d673a23-b3f7-4107-b9bc-35790e68e90e

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Theorems.hex_15.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_dualMap_injective
import Theorems.hex_84.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_isLocalRing_dual
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_ext_of_injective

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
theorem _root_.solution [IsLocalRing R] {φ : R →+* R'} (hφ : Function.Injective φ)
    {v v' : epsAt x ⟶ G} (h : IsTanAt G x v) (h' : IsTanAt G x v')
    (e : Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ v.left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ v'.left) :
    v = v' := by
  have := isLocalRing_dual (R := R)
  have : IsLocalHom (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom).hom :=
    ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩
  refine Over.OverMorphism.ext (ext_of_injective (R := DualNumber R) (dualMap_injective hφ) ?_ e)
  have hc := Spec_closedPoint (f := CommRingCat.ofHom (TrivSqZeroExt.fstHom R R R).toRingHom)
  have e1 := congrArg (fun g => g (IsLocalRing.closedPoint R)) (h.trans h'.symm)
  simp only [Scheme.Hom.comp_apply] at e1
  exact hc ▸ e1
end GlobalTheory.CompanionTheory.Ar.LieTangent
