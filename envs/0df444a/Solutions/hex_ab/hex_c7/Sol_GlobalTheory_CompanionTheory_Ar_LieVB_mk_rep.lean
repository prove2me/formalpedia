-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.mk_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:40:45.307007+00:00
-- url     : https://prove2.me/submissions/614d0a10-d211-4e4f-9b6f-d03a783705fe

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_39.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_spec_comp__612e66254efe
import Theorems.hex_b4.hex_c3.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieVB_point_eq__58c8398f18c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {T T' : Type} [CommRing T] [CommRing T']
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {x : Spec (CommRingCat.of T) ⟶ X} {ε : B →+* T}
  {M N : Type} [AddCommGroup M] [Module T M] [Module Tᵐᵒᵖ M] [IsCentralScalar T M]
  [AddCommGroup N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (hc : IsChart J J₀) (hε : IsUnitIn J x ε) (f : B →+* TrivSqZeroExt T M) (hf : Lifts A ε f) :
    ∃ u : LieEx.ob x M ⟶ G, u.left = Spec.map (CommRingCat.ofHom f) ≫ J ∧ LieEx.zsec x ≫ u = 1 := by
  have h1 : (TrivSqZeroExt.fstHom T T M).toRingHom.comp f = ε := RingHom.ext hf.1
  have h2 : f.comp (algebraMap A B) =
      (algebraMap T (TrivSqZeroExt T M)).comp (ε.comp (algebraMap A B)) := by
    refine RingHom.ext fun a => ?_
    ext
    · simpa [TrivSqZeroExt.algebraMap_eq_inl] using hf.1 _
    · simpa [TrivSqZeroExt.algebraMap_eq_inl] using hf.2 a
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom f) ≫ J) ?_, rfl, ?_⟩
  · change (Spec.map (CommRingCat.ofHom f) ≫ J) ≫ G.hom = Spec.map _ ≫ x
    rw [Category.assoc, hc, ← Category.assoc, spec_comp', h2, point_eq' hc hε, ← Category.assoc, spec_comp']
  · apply Over.OverMorphism.ext
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom f) ≫ J = _
    rw [← Category.assoc, spec_comp', h1, hε]
end GlobalTheory.CompanionTheory.Ar.LieVB
