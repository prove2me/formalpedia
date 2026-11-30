-- Prove2me | solution 1 for UpperTheory.represented_by_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:32:57.408132+00:00
-- url     : https://prove2.me/submissions/966f8cc9-0941-4dbc-bf59-c2b356aeec62

import Mathlib
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
import Definitions.hex_58.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_RepresentedByUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
namespace UpperTheory
private theorem specOf_inj {B : Type} [CommRing B] {T : Scheme.{0}} [IsAffine T] {ξ ξ' : B →+* Γ(T, ⊤)}
    (h : specOf ξ = specOf ξ') : ξ = ξ' := by
  have h1 := (cancel_epi T.toSpecΓ).1 h
  have h2 := Spec.map_injective h1
  exact congrArg CommRingCat.Hom.hom h2
private theorem exists_specOf {B : Type} [CommRing B] {T : Scheme.{0}} (f : T ⟶ Spec (CommRingCat.of B)) :
    ∃ ξ : B →+* Γ(T, ⊤), specOf ξ = f := by
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ f.appTop).hom, ?_⟩
  rw [specOf, CommRingCat.ofHom_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
private theorem map_eq_top {B : Type} [CommRing B] (J : Ideal B) (U : (Spec (CommRingCat.of B)).Opens)
    (hU : IsCompl' J U) {T : Scheme.{0}} [IsAffine T] (ξ : B →+* Γ(T, ⊤)) (h : ∀ t : T, specOf ξ t ∈ U) :
    J.map ξ = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal _ hne
  have hbij : Function.Surjective T.toSpecΓ :=
    (T.toSpecΓ.homeomorph).surjective
  obtain ⟨t, ht⟩ := hbij (show Spec Γ(T, ⊤) from (⟨m, hm.isPrime⟩ : PrimeSpectrum Γ(T, ⊤)))
  have h1 := (hU _).1 (h t)
  apply h1
  rw [specOf_prime, ht]
  exact Ideal.map_le_iff_le_comap.1 hJm
end UpperTheory
end

set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut UpperTheory.Aff
open UpperTheory
namespace UpperTheory
theorem _root_.solution :
    ∀ {B : Type} [CommRing B] (J : Ideal B) (U : (Spec (CommRingCat.of B)).Opens), IsCompl' J U → ∀ (P : PSh) (ψ : ∀ T : Scheme.{0}, P.obj (op T) → (B →+* Γ(T, ⊤))), (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (x : P.obj (op T)), ψ T' (P.map f.op x) = f.appTop.hom.comp (ψ T x)) → (∀ (T : Scheme.{0}) (x : P.obj (op T)), J.map (ψ T x) = ⊤) → (∀ (T : Scheme.{0}) (ξ : B →+* Γ(T, ⊤)), J.map ξ = ⊤ → ∃! x, ψ T x = ξ) → ∃ φ : P ⟶ yoneda.obj (U : Scheme.{0}), (∀ (T : Scheme.{0}) (x : P.obj (op T)), φ.app (op T) x ≫ U.ι = specOf (ψ T x)) ∧ ∀ T : Scheme.{0}, IsAffine T → Function.Bijective (φ.app (op T)) := by
  intro B _ J U hU P ψ hnat htop huniq
  have hfac : ∀ (T : Scheme.{0}) (x : P.obj (op T)),
      (pointsMap J U hU P ψ hnat htop).app (op T) x ≫ U.ι = specOf (ψ T x) := fun T x =>
    IsOpenImmersion.lift_fac _ _ _
  refine ⟨pointsMap J U hU P ψ hnat htop, hfac, fun T hT => ⟨fun x y hxy => ?_, fun g => ?_⟩⟩
  · have h1 : specOf (ψ T x) = specOf (ψ T y) := by
      rw [← hfac, ← hfac, hxy]
    exact (huniq T _ (htop T x)).unique rfl (specOf_inj h1).symm
  · obtain ⟨ξ, hξ⟩ := exists_specOf (g ≫ U.ι)
    have hmem : ∀ t : T, specOf ξ t ∈ U := fun t => by
      rw [hξ]
      have h2 : (g ≫ U.ι) t ∈ Set.range U.ι := ⟨(show T ⟶ (U : Scheme.{0}) from g) t, rfl⟩
      rwa [Scheme.Opens.range_ι] at h2
    obtain ⟨x, hx, -⟩ := huniq T ξ (map_eq_top J U hU ξ hmem)
    refine ⟨x, (cancel_mono U.ι).1 ?_⟩
    rw [hfac, hx, hξ]
end UpperTheory
