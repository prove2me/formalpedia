-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_split_of_sepClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:08.71135+00:00
-- url     : https://prove2.me/submissions/5460dcf7-1e90-45ba-b98c-933860f970df

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Theorems.hex_1a.hex_02.Thm_WeilConjectures_Etale_etale_tensorMap
import Theorems.hex_df.hex_6e.Thm_WeilConjectures_Etale_exists_etale_ratPt
import Theorems.hex_ab.hex_f0.Thm_WeilConjectures_Etale_exists_etale_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_split_of_sepClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct Polynomial

namespace WeilConjectures.Etale

universe u v

section RatPt

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Module.Finite A B]
  [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra.Etale B C]

end RatPt

section Field

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

/-- Étale local splitting of a finite algebra at a separably closed point -/
theorem _root_.solution {Ω : Type v} [Field Ω] [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → q.comap (algebraMap A B) = RingHom.ker (algebraMap A Ω) →
      (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (φ : A' →ₐ[A] Ω) (a : A') (_ : φ a ≠ 0) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      algebraMap A' (A' ⊗[A] B) a ∈ Ideal.span (Set.range h) ∧
      (∀ i, (q i).comap (algebraMap A B) = RingHom.ker (algebraMap A Ω)) := by
  obtain ⟨A₁, _, _, _, φ₁, hψ⟩ := exists_etale_ratPt C Q hQ
  set P₁ := RingHom.ker φ₁.toRingHom
  have : P₁.IsPrime := RingHom.ker_isPrime _
  let B₁ := A₁ ⊗[A] B
  let C₁ : Ideal B₁ → Type u := fun q₁ ↦ A₁ ⊗[A] C (q₁.comap (algebraMap B B₁))
  let instB : ∀ q₁, Algebra B₁ (C₁ q₁) := fun q₁ ↦
    (tensorMap A B (C (q₁.comap (algebraMap B B₁))) A₁).toRingHom.toAlgebra
  have instE : ∀ q₁, Algebra.Etale B₁ (C₁ q₁) := fun q₁ ↦
    etale_tensorMap A B (C (q₁.comap (algebraMap B B₁))) A₁
  have instT : ∀ q₁, IsScalarTower A₁ B₁ (C₁ q₁) := fun q₁ ↦ IsScalarTower.of_algebraMap_eq
    (fun x ↦ by
      change x ⊗ₜ[A] (1 : C _) = (tensorMap A B (C (q₁.comap (algebraMap B B₁))) A₁) (x ⊗ₜ 1)
      simp)

  let ψ₁ : ∀ (q₁ : Ideal B₁) [q₁.IsPrime] [q₁.LiesOver P₁], C₁ q₁ →ₐ[B₁] q₁.ResidueField :=
    fun q₁ _ hlo ↦
    let ψ := (hψ q₁ hlo.over.symm).choose
    have hψc := (hψ q₁ hlo.over.symm).choose_spec
    let ψA : C (q₁.comap (algebraMap B B₁)) →ₐ[A] q₁.ResidueField :=
      { ψ with
        commutes' := fun a ↦ by
          change ψ (algebraMap A _ a) = _
          rw [IsScalarTower.algebraMap_apply A B, ← RingHom.comp_apply, hψc]
          simp only [RingHom.comp_apply]
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] }
    let L : C₁ q₁ →ₐ[A] q₁.ResidueField := Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom A A₁ q₁.ResidueField) ψA (fun _ _ ↦ .all _ _)
    have hL : ∀ z : B₁, L (algebraMap B₁ (C₁ q₁) z) = algebraMap B₁ _ z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul x b =>
        change L ((tensorMap A B (C (q₁.comap (algebraMap B B₁))) A₁) (x ⊗ₜ b)) = _
        rw [tensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          IsScalarTower.coe_toAlgHom']
        erw [Algebra.TensorProduct.lift_tmul]
        have hb := RingHom.congr_fun hψc b
        simp only [RingHom.comp_apply] at hb
        change algebraMap A₁ q₁.ResidueField x * ψ (algebraMap B _ b) = _
        rw [hb, IsScalarTower.algebraMap_apply A₁ B₁ q₁.ResidueField, ← map_mul]
        congr 1
        change (x ⊗ₜ[A] (1 : B)) * ((1 : A₁) ⊗ₜ[A] b) = x ⊗ₜ[A] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    { L with commutes' := hL }
  obtain ⟨A₂, _, _, _, χ, a, ha, n, q', h', σ', hq'p, hσ', hdisj, hcov, hq'over⟩ :=
    exists_etale_split (A := A₁) (B := B₁) P₁ C₁ ψ₁

  let _ : Algebra A A₂ := ((algebraMap A₁ A₂).comp (algebraMap A A₁)).toAlgebra
  have : IsScalarTower A A₁ A₂ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.Etale A A₂ := Algebra.Etale.comp A A₁ A₂
  let ι₁ : P₁.ResidueField →+* Ω := Ideal.ResidueField.lift P₁ φ₁.toRingHom le_rfl
    (fun x hx ↦ by
      simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff]
      exact Ne.isUnit hx)
  have hι₁ : ∀ y : A₁, ι₁ (algebraMap A₁ _ y) = φ₁ y := fun y ↦
    Ideal.ResidueField.lift_algebraMap _ _ _ _ y
  let φ : A₂ →ₐ[A] Ω :=
    { ι₁.comp χ.toRingHom with
      commutes' := fun a₀ ↦ by
        change ι₁ (χ (algebraMap A₁ A₂ (algebraMap A A₁ a₀))) = _
        rw [χ.commutes, hι₁, φ₁.commutes] }
  have hφa : φ a ≠ 0 := by
    change ι₁ (χ a) ≠ 0
    exact (map_ne_zero ι₁).2 ha
  let E : A₂ ⊗[A₁] B₁ ≃ₐ[A₂] A₂ ⊗[A] B :=
    Algebra.TensorProduct.cancelBaseChange A A₁ A₂ A₂ B
  have hE1 : ∀ b : B, E ((1 : A₂) ⊗ₜ ((1 : A₁) ⊗ₜ b)) = (1 : A₂) ⊗ₜ b := fun b ↦ by
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  let q : Fin n → Ideal B := fun i ↦ (q' i).comap (algebraMap B B₁)
  let iC : ∀ i, C (q i) →+* C₁ (q' i) := fun i ↦
    (Algebra.TensorProduct.includeRight (R := A) (A := A₁) (B := C (q i))).toRingHom
  refine ⟨A₂, inferInstance, inferInstance, inferInstance, φ, a, hφa, n, q,
    fun i ↦ E (h' i), fun i ↦ (Localization.awayMap E.toRingHom (h' i)).comp
      ((σ' i).comp (iC i)), fun i ↦ Ideal.comap_isPrime _ _, ?_, ?_, ?_, ?_⟩
  · intro i
    refine RingHom.ext fun b ↦ ?_
    have h1 : iC i (algebraMap B (C (q i)) b) = algebraMap B₁ (C₁ (q' i)) ((1 : A₁) ⊗ₜ b) := by
      change (1 : A₁) ⊗ₜ[A] algebraMap B (C (q i)) b =
        (tensorMap A B (C (q i)) A₁) (1 ⊗ₜ b)
      simp
    have h2 := RingHom.congr_fun (hσ' i) ((1 : A₁) ⊗ₜ b)
    simp only [RingHom.comp_apply] at h2
    change Localization.awayMap E.toRingHom (h' i) (σ' i (iC i (algebraMap B _ b))) =
      algebraMap (A₂ ⊗[A] B) (Localization.Away (E (h' i))) ((1 : A₂) ⊗ₜ b)
    rw [h1, h2, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    change algebraMap (A₂ ⊗[A] B) _ (E ((1 : A₂) ⊗ₜ ((1 : A₁) ⊗ₜ b))) = _
    rw [hE1 b]
    rfl
  · intro i j hij
    rw [← map_mul, hdisj i j hij, map_zero]
  · have := Ideal.mem_map_of_mem E.toRingHom hcov
    rw [Ideal.map_span, ← Set.range_comp] at this
    have ha' : E.toRingHom (algebraMap A₂ _ a) = algebraMap A₂ (A₂ ⊗[A] B) a := E.commutes a
    rw [ha'] at this
    exact this
  · intro i
    have h1 : (q' i).comap (algebraMap A₁ B₁) = P₁ := (Ideal.LiesOver.over (P := q' i) (p := P₁)).symm
    change ((q' i).comap (algebraMap B B₁)).comap (algebraMap A B) = _
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq A A₁ B₁,
      ← Ideal.comap_comap, h1]
    ext x
    simp [P₁]

end Field

end WeilConjectures.Etale

end
