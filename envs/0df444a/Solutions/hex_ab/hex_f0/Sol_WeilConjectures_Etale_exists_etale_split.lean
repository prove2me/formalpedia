-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_split
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:24:54.927165+00:00
-- url     : https://prove2.me/submissions/f2de8f65-a164-4d1a-95aa-158dc1069a9a

import Mathlib
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Theorems.hex_1a.hex_02.Thm_WeilConjectures_Etale_etale_tensorMap
import Theorems.hex_ce.hex_9b.Thm_WeilConjectures_Etale_exists_etale_local_section

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_split`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open TensorProduct

namespace WeilConjectures.Etale

universe u

section Transport

variable {A₂ B₂ C : Type u} [CommRing A₂] [CommRing B₂] [CommRing C] [Algebra A₂ B₂] [Algebra B₂ C]
  (P₂ : Ideal A₂) [P₂.IsPrime]

end Transport

section Assemble

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in

/-- Étale local splitting of a finite algebra at a prime -/
theorem _root_.solution (P : Ideal A) [P.IsPrime]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)] [∀ q, Algebra A (C q)]
    [∀ q, IsScalarTower A B (C q)] [∀ q, Algebra.Etale B (C q)]
    (ψ : ∀ (q : Ideal B) [q.IsPrime] [q.LiesOver P], C q →ₐ[B] q.ResidueField) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (χ : A' →ₐ[A] P.ResidueField) (a : A') (_ : χ a ≠ 0) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := B)).toRingHom) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      algebraMap A' (A' ⊗[A] B) a ∈ Ideal.span (Set.range h) ∧ (∀ i, (q i).LiesOver P) := by

  obtain ⟨A₂, _, _, _, P₂, _, _, n, e, he, P', _, _, hκ₂, hne, hlast⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (R := A) (S := B) P
  let B₂ := A₂ ⊗[A] B
  let iR : B →+* B₂ := (Algebra.TensorProduct.includeRight (R := A) (A := A₂) (B := B)).toRingHom
  let q : Fin n → Ideal B := fun i ↦ (P' i).comap iR
  have hqprime : ∀ i, (q i).IsPrime := fun i ↦ Ideal.comap_isPrime _ _
  have hqover : ∀ i, (q i).LiesOver P := by
    intro i
    refine ⟨?_⟩
    have h1 : (P' i).comap (algebraMap A₂ B₂) = P₂ :=
      (Ideal.LiesOver.over (P := P' i) (p := P₂)).symm
    have h2 : P₂.comap (algebraMap A A₂) = P := (Ideal.LiesOver.over (P := P₂) (p := P)).symm
    rw [← h2, ← h1, Ideal.under, Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
    congr 1
    ext a₀
    simp [iR, Algebra.algebraMap_eq_smul_one]

  let C₂ : Fin n → Type u := fun i ↦ A₂ ⊗[A] C (q i)
  let instB : ∀ i, Algebra B₂ (C₂ i) := fun i ↦
    (tensorMap A B (C (q i)) A₂).toRingHom.toAlgebra
  have instE : ∀ i, Algebra.Etale B₂ (C₂ i) := fun i ↦ etale_tensorMap A B (C (q i)) A₂
  have instT : ∀ i, IsScalarTower A₂ B₂ (C₂ i) := fun i ↦ IsScalarTower.of_algebraMap_eq
    (fun x ↦ by
      change x ⊗ₜ[A] (1 : C (q i)) = (tensorMap A B (C (q i)) A₂) (x ⊗ₜ 1)
      simp)
  let ψ₂ : ∀ i, C₂ i →ₐ[B₂] (P' i).ResidueField := fun i ↦
    let μ : (q i).ResidueField →ₐ[A] (P' i).ResidueField :=
      Ideal.ResidueField.mapₐ (q i) (P' i)
        (Algebra.TensorProduct.includeRight (R := A) (A := A₂) (B := B)) rfl
    let L : C₂ i →ₐ[A] (P' i).ResidueField := Algebra.TensorProduct.lift
      (IsScalarTower.toAlgHom A A₂ (P' i).ResidueField)
      ((μ.comp ((ψ (q i)).restrictScalars A))) (fun _ _ ↦ .all _ _)
    have hL : ∀ z : B₂, L (algebraMap B₂ (C₂ i) z) = algebraMap B₂ _ z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | tmul x b =>
        change L ((tensorMap A B (C (q i)) A₂) (x ⊗ₜ b)) = _
        rw [tensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          IsScalarTower.coe_toAlgHom']
        erw [Algebra.TensorProduct.lift_tmul]
        simp only [AlgHom.coe_comp, Function.comp_apply,
          AlgHom.coe_restrictScalars', AlgHom.commutes, μ, Ideal.ResidueField.mapₐ_apply,
          Ideal.ResidueField.map_algebraMap, IsScalarTower.coe_toAlgHom']
        rw [IsScalarTower.algebraMap_apply A₂ B₂ (P' i).ResidueField, ← map_mul]
        congr 1
        change (x ⊗ₜ[A] (1 : B)) * ((1 : A₂) ⊗ₜ[A] b) = x ⊗ₜ[A] b
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    { L with commutes' := hL }

  have hpiece : ∀ i : Fin n, ∃ (A₃ : Type u) (_ : CommRing A₃) (_ : Algebra A₂ A₃)
      (_ : Algebra.Etale A₂ A₃) (χ₃ : A₃ →ₐ[A₂] P₂.ResidueField) (h₃ : A₃ ⊗[A₂] B₂)
      (σ₃ : C₂ i →+* Localization.Away h₃),
      σ₃.comp (algebraMap B₂ (C₂ i)) = (algebraMap (A₃ ⊗[A₂] B₂) (Localization.Away h₃)).comp
        (Algebra.TensorProduct.includeRight (R := A₂) (A := A₃) (B := B₂)).toRingHom ∧
      h₃ * (1 ⊗ₜ e i.castSucc) = h₃ ∧
      ∀ 𝔮 : Ideal (A₃ ⊗[A₂] B₂), 𝔮.IsPrime →
        𝔮.comap (algebraMap A₃ (A₃ ⊗[A₂] B₂)) = RingHom.ker χ₃.toRingHom →
        𝔮.comap (Algebra.TensorProduct.includeRight (R := A₂) (A := A₃) (B := B₂)).toRingHom =
          P' i → h₃ ∉ 𝔮 := fun i ↦
    exists_etale_local_section (A := A₂) (B := B₂) (C := C₂ i) P₂ (e i.castSucc)
      (he.idem _) (P' i) (hne i) (fun r' _ _ hr' ↦ (hlast r' ‹_› ‹_›).2 i hr') (ψ₂ i)

  have key : ∀ S : Finset (Fin n), ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A₂ A')
      (_ : Algebra.Etale A₂ A') (χ' : A' →ₐ[A₂] P₂.ResidueField), ∀ i ∈ S,
      ∃ (hh : A' ⊗[A₂] B₂) (σ : C₂ i →+* Localization.Away hh),
        σ.comp (algebraMap B₂ (C₂ i)) = (algebraMap (A' ⊗[A₂] B₂) (Localization.Away hh)).comp
          (Algebra.TensorProduct.includeRight (R := A₂) (A := A') (B := B₂)).toRingHom ∧
        hh * (1 ⊗ₜ e i.castSucc) = hh ∧
        ∀ 𝔮 : Ideal (A' ⊗[A₂] B₂), 𝔮.IsPrime →
          𝔮.comap (algebraMap A' (A' ⊗[A₂] B₂)) = RingHom.ker χ'.toRingHom →
          𝔮.comap (Algebra.TensorProduct.includeRight (R := A₂) (A := A') (B := B₂)).toRingHom =
            P' i → hh ∉ 𝔮 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨A₂, inferInstance, inferInstance, inferInstance,
        IsScalarTower.toAlgHom A₂ A₂ _, by simp⟩
    | insert j S hj ih =>
      obtain ⟨A', _, _, _, χ', hS⟩ := ih
      obtain ⟨A₃, _, _, _, χ₃, h₃, σ₃, hσ₃, he₃, hav₃⟩ := hpiece j
      have : Algebra.Etale A₂ (A' ⊗[A₂] A₃) := Algebra.Etale.comp A₂ A' (A' ⊗[A₂] A₃)
      let χ₄ : A' ⊗[A₂] A₃ →ₐ[A₂] P₂.ResidueField :=
        Algebra.TensorProduct.lift χ' χ₃ (fun _ _ ↦ .all _ _)
      refine ⟨A' ⊗[A₂] A₃, inferInstance, inferInstance, this, χ₄, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact transport_section P₂ Algebra.TensorProduct.includeRight χ₃ χ₄
          (Algebra.TensorProduct.lift_comp_includeRight' _ _ _) _ _ h₃ σ₃ hσ₃ he₃ hav₃
      · obtain ⟨hh, σ, hσ, hhe, hav⟩ := hS i hi
        exact transport_section P₂ Algebra.TensorProduct.includeLeft χ' χ₄
          (Algebra.TensorProduct.lift_comp_includeLeft _ _ _) _ _ hh σ hσ hhe hav
  obtain ⟨A₅, _, _, _, χ₅, hall⟩ := key Finset.univ
  choose hfin σfin hσfin hefin havfin using fun i ↦ hall i (Finset.mem_univ i)

  have : (RingHom.ker χ₅.toRingHom).IsPrime := RingHom.ker_isPrime _
  obtain ⟨a, ha, hmem⟩ := exists_algebraMap_mem_of_forall_not_liesOver
    (RingHom.ker χ₅.toRingHom) (Ideal.span (Set.range hfin)) (fun 𝔮 h𝔮 hle hco ↦ by
      let 𝔮B := 𝔮.comap (Algebra.TensorProduct.includeRight (R := A₂) (A := A₅)
        (B := B₂)).toRingHom
      have : 𝔮B.IsPrime := Ideal.comap_isPrime _ _
      have hlo : 𝔮B.LiesOver P₂ := by
        refine ⟨?_⟩
        ext x
        simp only [Ideal.under, Ideal.mem_comap, 𝔮B, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]
        rw [IsScalarTower.algebraMap_apply A₂ A₅ (A₅ ⊗[A₂] B₂), ← Ideal.mem_comap, hco,
          RingHom.mem_ker]
        change x ∈ P₂ ↔ χ₅ (algebraMap A₂ A₅ x) = 0
        rw [χ₅.commutes, Ideal.algebraMap_residueField_eq_zero]
      obtain ⟨hl, hP⟩ := hlast 𝔮B this hlo
      obtain ⟨j, hj⟩ : ∃ j, e j ∉ 𝔮B := by
        by_contra hc
        push Not at hc
        exact ‹𝔮B.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).2
          (he.complete ▸ Ideal.sum_mem _ (fun j _ ↦ hc j)))
      induction j using Fin.lastCases with
      | last => exact hj hl
      | cast i =>
        exact havfin i 𝔮 h𝔮 hco (hP i hj) (hle (Ideal.subset_span ⟨i, rfl⟩)))

  let _ : Algebra A A₅ := ((algebraMap A₂ A₅).comp (algebraMap A A₂)).toAlgebra
  have : IsScalarTower A A₂ A₅ := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.Etale A A₅ := Algebra.Etale.comp A A₂ A₅
  let e₂ : P.ResidueField ≃ₐ[A] P₂.ResidueField := AlgEquiv.ofBijective _ hκ₂
  let χ : A₅ →ₐ[A] P.ResidueField := e₂.symm.toAlgHom.comp (χ₅.restrictScalars A)
  have hχa : χ a ≠ 0 := by
    intro h0
    apply ha
    change χ₅ a = 0
    have : e₂.symm (χ₅ a) = 0 := h0
    rwa [map_eq_zero_iff _ e₂.symm.injective] at this
  let E : A₅ ⊗[A₂] B₂ ≃ₐ[A₅] A₅ ⊗[A] B :=
    Algebra.TensorProduct.cancelBaseChange A A₂ A₅ A₅ B
  have hE1 : ∀ b : B, E ((1 : A₅) ⊗ₜ ((1 : A₂) ⊗ₜ b)) = (1 : A₅) ⊗ₜ b := fun b ↦ by
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul]
  let iC : ∀ i, C (q i) →+* C₂ i := fun i ↦
    (Algebra.TensorProduct.includeRight (R := A) (A := A₂) (B := C (q i))).toRingHom
  refine ⟨A₅, inferInstance, inferInstance, inferInstance, χ, a, hχa, n, q,
    fun i ↦ E (hfin i), fun i ↦ (Localization.awayMap E.toRingHom (hfin i)).comp
      ((σfin i).comp (iC i)), hqprime, ?_, ?_, ?_, hqover⟩
  · intro i
    refine RingHom.ext fun b ↦ ?_
    have h1 : iC i (algebraMap B (C (q i)) b) = algebraMap B₂ (C₂ i) ((1 : A₂) ⊗ₜ b) := by
      change (1 : A₂) ⊗ₜ[A] algebraMap B (C (q i)) b = (tensorMap A B (C (q i)) A₂) (1 ⊗ₜ b)
      simp
    have h2 := RingHom.congr_fun (hσfin i) ((1 : A₂) ⊗ₜ b)
    simp only [RingHom.comp_apply] at h2
    change Localization.awayMap E.toRingHom (hfin i) (σfin i (iC i (algebraMap B _ b))) =
      algebraMap (A₅ ⊗[A] B) (Localization.Away (E (hfin i))) ((1 : A₅) ⊗ₜ b)
    rw [h1, h2, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    change algebraMap (A₅ ⊗[A] B) _ (E ((1 : A₅) ⊗ₜ ((1 : A₂) ⊗ₜ b))) = _
    rw [hE1 b]
    rfl
  · intro i j hij
    rw [← map_mul, ← hefin i, ← hefin j]
    have : e i.castSucc * e j.castSucc = 0 :=
      he.ortho (fun h ↦ hij (Fin.castSucc_injective _ h))
    rw [show hfin i * (1 ⊗ₜ e i.castSucc) * (hfin j * (1 ⊗ₜ e j.castSucc)) =
      hfin i * hfin j * (1 ⊗ₜ (e i.castSucc * e j.castSucc)) by
        rw [← one_mul (1 : A₅), ← Algebra.TensorProduct.tmul_mul_tmul, one_mul]; ring,
      this, tmul_zero, mul_zero, map_zero]
  · have := Ideal.mem_map_of_mem E.toRingHom hmem
    rw [Ideal.map_span, ← Set.range_comp] at this
    have ha' : E.toRingHom (algebraMap A₅ _ a) = algebraMap A₅ (A₅ ⊗[A] B) a := E.commutes a
    rw [ha'] at this
    exact this

end Assemble

end WeilConjectures.Etale

end
