-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.exists_emb_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:06:13.848866+00:00
-- url     : https://prove2.me/submissions/6eaef34b-2e92-4bd6-ad04-4bd17202794e

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.TensorOrderReduction
open scoped TensorProduct
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
namespace GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] (Γ : QFGroup R T) (A : Subalgebra R (T → R)) (j : Γ.G.left ⟶ Spec (CommRingCat.of A)), Γ.IsEmb A j → IsOpenImmersion j → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [Algebra R R'] (Γ' : QFGroup R' T) (F : Γ'.G.left ⟶ Γ.G.left), Γ'.IsBaseChange Γ (algebraMap R R') F → ∀ (ev : R' ⊗[R] A →ₐ[R'] (T → R')), (∀ (a : A) (t : T), ev (1 ⊗ₜ[R] a) t = algebraMap R R' (a.1 t)) → ∃ j' : Γ'.G.left ⟶ Spec (CommRingCat.of (R' ⊗[R] A)), IsOpenImmersion j' ∧ (∀ t : T, (Γ'.pt t).left ≫ j' = Spec.map (CommRingCat.ofHom ((algebraMap R' (FractionRing R')).comp ((Pi.evalRingHom (fun _ : T => R') t).comp ev.toRingHom)))) ∧ ∀ (Q : PrimeSpectrum (R' ⊗[R] A)) (g : Γ.G.left), (∀ a : A, (1 : R') ⊗ₜ[R] a ∈ Q.asIdeal ↔ a ∈ (j g).asIdeal) → ∃ g' : Γ'.G.left, j' g' = Q := by
  intro R _ _ T _ Γ A j hj ho R' _ _ _ Γ' F hF ev hev
  let iL : R' →+* R' ⊗[R] A := Algebra.TensorProduct.includeLeftRingHom
  let iR : A →+* R' ⊗[R] A := (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := A)).toRingHom
  have sq : IsPullback (Spec.map (CommRingCat.ofHom iL)) (Spec.map (CommRingCat.ofHom iR))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R R' A)
  have w : Γ'.G.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')) =
      (F ≫ j) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    rw [Category.assoc, hj.isOver, hF.cart.w]
  let j' := sq.lift Γ'.G.hom (F ≫ j) w
  have h1 : j' ≫ Spec.map (CommRingCat.ofHom iL) = Γ'.G.hom := sq.lift_fst _ _ _
  have h2 : j' ≫ Spec.map (CommRingCat.ofHom iR) = F ≫ j := sq.lift_snd _ _ _
  have sq' : IsPullback F j' j (Spec.map (CommRingCat.ofHom iR)) := by
    refine IsPullback.of_bot ?_ h2.symm sq.flip
    rw [h1, hj.isOver]
    exact hF.cart
  refine ⟨j', MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq' ho, fun t => ?_, fun Q g hQ => ?_⟩
  · obtain ⟨B, _, i, k, k', σ, hk, hki, hki', -, hσ, hσ'⟩ := hF.pts
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, h1, Over.w (Γ'.pt t), ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map _ = _
      congr 2
      ext r
      exact congrArg (algebraMap R' (FractionRing R')) (congrFun (ev.commutes r) t).symm
    · obtain ⟨ρ, hρ⟩ := Spec.map_surjective (σ t ≫ j)
      have e1 : ρ ≫ CommRingCat.ofHom k = CommRingCat.ofHom ((algebraMap R (FractionRing R)).comp
          ((Pi.evalRingHom (fun _ : T => R) t).comp A.val.toRingHom)) := Spec.map_injective (by
        rw [Spec.map_comp, hρ, ← Category.assoc, hσ, hj.pt t])
      have e2 : ∀ a : A, ρ.hom a = i (a.1 t) := fun a => hk (by
        have : k (ρ.hom a) = algebraMap R (FractionRing R) (a.1 t) := congrArg (fun φ => φ.hom a) e1
        exact this.trans (congrArg (fun φ : R →+* FractionRing R => φ (a.1 t)) hki).symm)
      rw [Category.assoc, h2, ← Category.assoc, ← hσ', Category.assoc, ← hρ, ← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      change k' (ρ.hom a) = algebraMap R' (FractionRing R') (ev (1 ⊗ₜ[R] a) t)
      rw [e2, hev]
      exact congrArg (fun φ : R →+* FractionRing R' => φ (a.1 t)) hki'
  · have hg : j g = Spec.map (CommRingCat.ofHom iR) Q := by
      apply PrimeSpectrum.ext
      ext a
      exact (hQ a).symm
    obtain ⟨g', -, h⟩ := Scheme.exists_preimage_of_isPullback sq' g Q hg
    exact ⟨g', h⟩
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
