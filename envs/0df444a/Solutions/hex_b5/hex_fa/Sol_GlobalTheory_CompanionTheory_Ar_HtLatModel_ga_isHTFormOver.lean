-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HtLatModel.ga_isHTFormOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:49:34.033429+00:00
-- url     : https://prove2.me/submissions/82575f3e-935f-49d6-b295-3f82eef7343b

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Theorems.hex_5c.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_triv_torsion
import Theorems.hex_53.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_HtLatModel_ga_torsion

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HtLatModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {G : Over X} [GrpObj G] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.HtLatModel
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (x : Spec (CommRingCat.of R) ⟶ X) (k : R →+* Ω)
    (hk : Spec.map (CommRingCat.ofHom k) ≫ x = ξ) (N : ℕ) (hN : IsUnit (N : R)) :
    (LieInh.gaLie ξ).IsHTFormOver N x k LinearMap.id := by
  have hs : Subsingleton (R ⧸ Ideal.span {(N : R)}) :=
    Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 hN)
  have hs' : Subsingleton (DualNumber (R ⧸ Ideal.span {(N : R)})) :=
    ⟨fun a b => TrivSqZeroExt.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  have he : IsEmpty (Spec (CommRingCat.of (DualNumber (R ⧸ Ideal.span {(N : R)})))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum _))
  refine ⟨inferInstance, Unit, inferInstance, triv R, _, R, inferInstance, inferInstance, LieInh.gaLie x, k, 1,
    LinearMap.id, triv_torsion x N (ga_torsion x N hN), fun e => ?_, ⟨1, fun t => ?_, fun e => ?_⟩, fun _ => rfl⟩
  · symm
    refine (LieInh.map_gaPt (dualMap k) _ (Spec.map (CommRingCat.ofHom (algebraMap Ω (DualNumber Ω))) ≫ ξ) ?_ _).trans ?_
    · rw [← hk, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      congr 2
      ext <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
    · have : dualMap k (TrivSqZeroExt.inr e) = TrivSqZeroExt.inr (k e) := by ext <;> simp [dualMap]
      rw [this]
      rfl
  · simp [BT.valAt]
  · exact ⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _, isInitialOfIsEmpty.hom_ext _ _,
      Subsingleton.elim _ _⟩
end GlobalTheory.CompanionTheory.Ar.HtLatModel
