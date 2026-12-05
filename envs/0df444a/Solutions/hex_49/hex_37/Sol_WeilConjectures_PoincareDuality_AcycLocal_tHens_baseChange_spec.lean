-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange_spec
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:26.369714+00:00
-- url     : https://prove2.me/submissions/0bd8db3a-0f6d-4899-86ec-357d6707df84

import Mathlib
import Definitions.hex_1e.hex_d6.Def_WeilConjectures_PoincareDuality_AcycLocalOrigin
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Theorems.hex_3b.hex_b2.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite_pair
import Theorems.hex_0b.hex_b5.Thm_WeilConjectures_Etale_Henselization_eq_liftOut

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tHens_baseChange_spec`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

section Root

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem henselianRing_map_of_finite (I : Ideal A) [HenselianRing A I] : HenselianRing B (I.map (algebraMap A B)) where
  jac := map_le_jacobson_of_isIntegral HenselianRing.jac
  is_henselian f hf a₀ h₁ h₂ := exists_root_of_finite_pair I f hf a₀ h₁ h₂

end Root

end WeilConjectures.Etale.HenselPair
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

section THens

variable (A : Type) [CommRing A] (I : Ideal A)

open WeilConjectures.Etale.Henselization in

/-- Henselization along (I, X) and finite base change, on spectra -/
theorem _root_.solution (A' : Type) [CommRing A'] [Algebra A A'] [Module.Finite A A'] :
    letI := (tBase A I).toAlgebra
    ∃ e : THens A I ⊗[A] A' ≃+* THens A' (I.map (algebraMap A A')),
      ∀ a : A', e (1 ⊗ₜ a) = tBase A' (I.map (algebraMap A A')) a := by
  letI := (tBase A I).toAlgebra
  let I₁ : Ideal A' := I.map (algebraMap A A')
  let φ : A[X] →+* THens A I := algebraMap A[X] (THens A I)
  let φ' : A'[X] →+* THens A' I₁ := algebraMap A'[X] (THens A' I₁)
  let m : A[X] →+* A'[X] := Polynomial.mapRingHom (algebraMap A A')

  letI : Algebra A[X] (THens A' I₁) := (φ'.comp m).toAlgebra
  have htm : (tIdeal A I).map m ≤ tIdeal A' I₁ := by
    unfold tIdeal
    rw [Ideal.map_le_iff_le_comap]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro i hi
      rw [Ideal.mem_comap, Ideal.mem_comap, Polynomial.coe_mapRingHom, map_C]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem C (Ideal.mem_map_of_mem _ hi))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Ideal.mem_comap, Polynomial.coe_mapRingHom, map_X]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hIJ₁ : (tIdeal A I).map (algebraMap A[X] (THens A' I₁)) ≤ (tIdeal A' I₁).map φ' := by
    change (tIdeal A I).map (φ'.comp m) ≤ _
    rw [← Ideal.map_map]
    exact Ideal.map_mono htm
  let Φ₁ : THens A I →+* THens A' I₁ := liftOut (tIdeal A I) ((tIdeal A' I₁).map φ') hIJ₁
  have hΦ₁ : ∀ p : A[X], Φ₁ (φ p) = φ' (m p) := fun p ↦ liftOut_algebraMap _ _ hIJ₁ p

  letI : Algebra A (THens A' I₁) := ((tBase A' I₁).comp (algebraMap A A')).toAlgebra
  let f : THens A I →ₐ[A] THens A' I₁ :=
    { Φ₁ with
      commutes' := fun a ↦ by
        change Φ₁ (φ (C a)) = φ' (C (algebraMap A A' a))
        rw [hΦ₁, Polynomial.coe_mapRingHom, map_C] }
  let g : A' →ₐ[A] THens A' I₁ := { tBase A' I₁ with commutes' := fun _ ↦ rfl }
  let Φ : THens A I ⊗[A] A' →+* THens A' I₁ :=
    (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _).toRingHom
  have hΦ : ∀ (x : THens A I) (a : A'), Φ (x ⊗ₜ a) = Φ₁ x * φ' (C a) := fun x a ↦ by
    simp [Φ, f, g, tBase]; rfl

  let T := THens A I ⊗[A] A'
  let ρ : A'[X] →+* T := Polynomial.eval₂RingHom
    (Algebra.TensorProduct.includeRight : A' →ₐ[A] T).toRingHom (φ X ⊗ₜ (1 : A'))
  have hρC' : ∀ a : A', ρ (C a) = (1 : THens A I) ⊗ₜ a := by
    intro a
    change Polynomial.eval₂ _ _ (C a) = _
    rw [eval₂_C]; rfl
  have hρC : ∀ a : A, ρ (C (algebraMap A A' a)) = algebraMap (THens A I) T (φ (C a)) := by
    intro a
    rw [hρC', ← Algebra.TensorProduct.includeRight_apply (R := A) (A := THens A I),
      AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
    rfl
  have hρX : ρ X = algebraMap (THens A I) T (φ X) := by
    change Polynomial.eval₂ _ _ X = _
    rw [eval₂_X, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  let JT : Ideal T := ((tIdeal A I).map φ).map (algebraMap (THens A I) T)
  haveI : HenselianRing T JT :=
    WeilConjectures.Etale.HenselPair.henselianRing_map_of_finite ((tIdeal A I).map φ)
  have hXmem : (X : A[X]) ∈ tIdeal A I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hCmem : ∀ i ∈ I, (C i : A[X]) ∈ tIdeal A I := fun i hi ↦
    Ideal.mem_sup_left (Ideal.mem_map_of_mem C hi)
  have hinJT : ∀ p ∈ tIdeal A I, algebraMap (THens A I) T (φ p) ∈ JT := fun p hp ↦
    Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hp)
  letI : Algebra A'[X] T := ρ.toAlgebra
  have hIJ₂ : (tIdeal A' I₁).map (algebraMap A'[X] T) ≤ JT := by
    change (tIdeal A' I₁).map ρ ≤ JT
    rw [Ideal.map_le_iff_le_comap]
    unfold tIdeal
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro i hi
      change ρ (C (algebraMap A A' i)) ∈ JT
      rw [hρC]; exact hinJT _ (hCmem i hi)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ρ X ∈ JT
      rw [hρX]; exact hinJT _ hXmem
  let Ψ : THens A' I₁ →+* T := liftOut (tIdeal A' I₁) JT hIJ₂
  have hΨ : ∀ p : A'[X], Ψ (φ' p) = ρ p := fun p ↦ liftOut_algebraMap _ _ hIJ₂ p

  have hΦρ : Φ.comp ρ = φ' := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [RingHom.comp_apply, hρC', hΦ, map_one, one_mul]
    · change Φ (Polynomial.eval₂ _ _ X) = φ' X
      rw [eval₂_X, hΦ, map_one, map_one, mul_one, hΦ₁, Polynomial.coe_mapRingHom, map_X]
  have h1 : Φ.comp Ψ = RingHom.id _ := by
    have e1 := eq_liftOut (tIdeal A' I₁) ((tIdeal A' I₁).map φ') le_rfl (Φ.comp Ψ) fun p ↦ by
      change Φ (Ψ (φ' p)) = φ' p
      rw [hΨ]; exact RingHom.congr_fun hΦρ p
    have e2 := eq_liftOut (tIdeal A' I₁) ((tIdeal A' I₁).map φ') le_rfl (RingHom.id _)
      fun _ ↦ rfl
    exact e1.trans e2.symm

  letI : Algebra A[X] T := ((algebraMap (THens A I) T).comp φ).toAlgebra
  have hIJ₃ : (tIdeal A I).map (algebraMap A[X] T) ≤ JT := by
    change (tIdeal A I).map ((algebraMap (THens A I) T).comp φ) ≤ JT
    rw [← Ideal.map_map]
  have hΨΦ₁ : Ψ.comp Φ₁ = algebraMap (THens A I) T := by
    have e1 := eq_liftOut (tIdeal A I) JT hIJ₃ (Ψ.comp Φ₁) fun p ↦ by
      change Ψ (Φ₁ (φ p)) = algebraMap (THens A I) T (φ p)
      rw [hΦ₁, hΨ]
      revert p
      refine fun p ↦ RingHom.congr_fun (Polynomial.ringHom_ext (f := ρ.comp m)
        (g := (algebraMap (THens A I) T).comp φ) (fun a ↦ ?_) ?_) p
      · change ρ (m (C a)) = _
        rw [Polynomial.coe_mapRingHom, map_C, hρC]; rfl
      · change ρ (m X) = _
        rw [Polynomial.coe_mapRingHom, map_X, hρX]; rfl
    have e2 := eq_liftOut (tIdeal A I) JT hIJ₃ (algebraMap (THens A I) T) fun _ ↦ rfl
    exact e1.trans e2.symm
  have h2 : Ψ.comp Φ = RingHom.id _ := by
    refine RingHom.ext fun z ↦ ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x a =>
      change Ψ (Φ (x ⊗ₜ a)) = x ⊗ₜ a
      have hx := RingHom.congr_fun hΨΦ₁ x
      rw [RingHom.comp_apply] at hx
      rw [hΦ, map_mul, hΨ, hx, hρC', Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  refine ⟨RingEquiv.ofRingHom Φ Ψ h1 h2, fun a ↦ ?_⟩
  change Φ (1 ⊗ₜ a) = _
  rw [hΦ, map_one, one_mul]
  rfl

end THens

end WeilConjectures.PoincareDuality.AcycLocal
end

end
