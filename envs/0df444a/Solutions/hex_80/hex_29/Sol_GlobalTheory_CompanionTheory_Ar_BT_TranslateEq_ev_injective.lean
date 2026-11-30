-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.TranslateEq.ev_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:41:43.249351+00:00
-- url     : https://prove2.me/submissions/037a5d52-bef5-431b-a3a6-cea2843aa9f8

import Mathlib
import Definitions.hex_96.hex_56.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NonemptyEquivOfCardHom
import Definitions.hex_b7.hex_3f.Def_Development_AutomorphicSpectrum_ParallelStatements_ParallelGeometry_TensorOrderReduction
import Definitions.hex_9f.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharacterSectionMultiplicative
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Definitions.hex_5f.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsTensorOrderOfCover
import Theorems.hex_7f.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_BT_TranslateEq_sec_zero
import Theorems.hex_c1.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_BT_ValEmb_valAt_pull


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (C : Type) [CommRing C] [Algebra R C] (ev : C →ₐ[R] (T → R)) (τ : T → (C ≃+* C)), (∀ (t : T) (c : C) (h : T), ev (τ t c) h = ev c (t * h)) → ∀ (j : Γ.G.left ⟶ Spec (CommRingCat.of C)), IsOpenImmersion j → (∀ t : T, (Γ.pt t).left ≫ j = Spec.map (CommRingCat.ofHom ((algebraMap R (FractionRing R)).comp ((Pi.evalRingHom (fun _ : T => R) t).comp ev.toRingHom)))) → (∀ P : PrimeSpectrum C, ∃ (t : T) (g : Γ.G.left), ∀ c : C, c ∈ P.asIdeal ↔ τ t c ∈ (j g).asIdeal) → Function.Injective ev := by
  intro R _ _ T _ _ Γ C _ _ ev τ hτ j ho hpt hc
  rw [injective_iff_map_eq_zero]
  intro c hc0
  have hz : ∀ t, pullSec j (τ t c) = 0 := fun t =>
    sec_zero Γ _ fun u => by
      refine (ValEmb.valAt_pull j (Γ.pt u).left _ (hpt u) (τ t c)).trans ?_
      change algebraMap R (FractionRing R) (ev (τ t c) u) = 0
      rw [hτ, hc0, Pi.zero_apply, map_zero]
  by_contra hne
  have hI : (Submodule.span C {c}).annihilator ≠ ⊤ := by
    rw [Ne, Submodule.annihilator_eq_top_iff, Submodule.span_singleton_eq_bot]
    exact hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hI
  obtain ⟨t, g, hg⟩ := hc ⟨m, hm.isPrime⟩
  have h1 : (Spec (CommRingCat.of C)).presheaf.germ ⊤ (j g) trivial
      ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (τ t c)) = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (j.stalkMap g)).1
    rw [map_zero]
    have := Scheme.Hom.germ_stalkMap_apply j ⊤ g trivial ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (τ t c))
    rw [this]
    have h0 : j.app ⊤ ((Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom (τ t c)) = 0 := hz t
    rw [h0, map_zero]
  let p : PrimeSpectrum C := j g
  letI : Algebra C ((Spec (CommRingCat.of C)).presheaf.stalk p) := StructureSheaf.stalkAlgebra C p
  haveI : IsLocalization.AtPrime ((Spec (CommRingCat.of C)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk C p
  have h2 : algebraMap C ((Spec (CommRingCat.of C)).presheaf.stalk p) (τ t c) = 0 := h1
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ _).1 h2
  apply u.2
  have : (τ t).symm u ∈ m := hle (by
    rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul]
    apply (τ t).injective
    rw [map_mul, RingEquiv.apply_symm_apply, hu, map_zero])
  have := (hg _).1 this
  rwa [RingEquiv.apply_symm_apply] at this
end GlobalTheory.CompanionTheory.Ar.BT.TranslateEq
