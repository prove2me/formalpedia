-- Prove2me | solution 1 for CityToy.poly_rank
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:04:14.302411+00:00
-- url     : https://prove2.me/submissions/c5b6ec9d-4630-4d36-8ea4-4ea97514320d

import Mathlib
import Definitions.hex_d5.hex_ca.Def_CityToy


namespace CityToy

open Module

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Unpermuted graph incidence matrix. -/
def graphMat {m : ℕ} (f : Fin m → F → F) : Matrix (Fin m) (F × F) F :=
  fun i c => if f i c.1 = c.2 then 1 else 0

lemma mem_permGraph (π : Equiv.Perm (F × F)) (g : F → F) (c : F × F) :
    c ∈ permGraph F π g ↔ g (π.symm c).1 = (π.symm c).2 := by
  simp only [permGraph, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, rfl⟩; simp
  · intro h
    refine ⟨(π.symm c).1, ?_⟩
    have : ((π.symm c).1, g (π.symm c).1) = π.symm c := Prod.ext rfl h
    rw [this]; simp

lemma incidence_perm {m : ℕ} (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    incidence F (fun i => permGraph F π (f i)) = (graphMat f).submatrix id π.symm := by
  ext i c
  simp [incidence, graphMat, mem_permGraph]

lemma rank_incidence_perm {m : ℕ} (π : Equiv.Perm (F × F)) (f : Fin m → F → F) :
    (incidence F (fun i => permGraph F π (f i))).rank = (graphMat f).rank := by
  rw [incidence_perm]
  exact Matrix.rank_submatrix (graphMat f) (Equiv.refl _) π.symm

lemma graphMat_mulVec {m : ℕ} (f : Fin m → F → F) (v : F × F → F) (i : Fin m) :
    (graphMat f).mulVec v i = ∑ a : F, v (a, f i a) := by
  simp only [Matrix.mulVec, dotProduct, graphMat, Fintype.sum_prod_type, ite_mul, one_mul,
    zero_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_ite_eq]; simp

/-- Rank bound from an injective linear map whose composite has range of dimension `≤ 1`. -/
lemma rank_add_le {m : ℕ} {κ : Type} [Fintype κ] (A : Matrix (Fin m) κ F)
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : V →ₗ[F] (κ → F)) (hL : Function.Injective L)
    (hr : finrank F (LinearMap.range (A.mulVecLin ∘ₗ L)) ≤ 1) :
    A.rank + finrank F V ≤ Fintype.card κ + 1 := by
  set G := A.mulVecLin
  have h1 := LinearMap.finrank_range_add_finrank_ker G
  have h2 := LinearMap.finrank_range_add_finrank_ker (G ∘ₗ L)
  have hk : finrank F (LinearMap.ker (G ∘ₗ L)) ≤ finrank F (LinearMap.ker G) := by
    let R : LinearMap.ker (G ∘ₗ L) →ₗ[F] LinearMap.ker G :=
      L.restrict (p := LinearMap.ker (G ∘ₗ L)) (q := LinearMap.ker G) (fun x hx => by
        simpa using hx)
    apply LinearMap.finrank_le_finrank_of_injective (f := R)
    intro x y hxy
    apply Subtype.ext
    apply hL
    have := congrArg Subtype.val hxy
    simpa [R] using this
  have hrank : A.rank = finrank F (LinearMap.range G) := rfl
  rw [Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- The map `w ↦ ((α, β) ↦ w α)`. -/
def liftL : (F → F) →ₗ[F] (F × F → F) where
  toFun w c := w c.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The summation functional. -/
def sumL : (F → F) →ₗ[F] F where
  toFun w := ∑ a, w a
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma sumL_surj : Function.Surjective (sumL (F := F)) := by
  intro t
  refine ⟨fun a => if a = 0 then t else 0, ?_⟩
  simp [sumL]

lemma finrank_ker_sumL : finrank F (LinearMap.ker (sumL (F := F))) + 1 = Fintype.card F := by
  have h := LinearMap.finrank_range_add_finrank_ker (sumL (F := F))
  rw [LinearMap.range_eq_top.mpr sumL_surj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

lemma liftL_inj : Function.Injective (liftL (F := F)) := by
  intro w w' h
  funext a
  have := congrFun h (a, 0)
  simpa [liftL] using this

/-- The subspace `K` of kernel vectors common to all graph incidence matrices. -/
def Kspace : Submodule F (F × F → F) := (LinearMap.ker (sumL (F := F))).map liftL

lemma finrank_Kspace : finrank F (Kspace (F := F)) + 1 = Fintype.card F := by
  rw [Kspace, ← (Submodule.equivMapOfInjective _ liftL_inj _).finrank_eq]
  exact finrank_ker_sumL

end CityToy

namespace CityToy

open Module

set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma sum_evalCoeffs {d : ℕ} (hd : d + 2 ≤ Fintype.card F) (c : Fin (d + 1) → F) :
    ∑ x : F, evalCoeffs F c x = 0 := by
  simp only [evalCoeffs]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one F _ (by omega), mul_zero]

/-- The map `(w, t) ↦ ((α, β) ↦ w α + t β)`. -/
def polyL : ((F → F) × F) →ₗ[F] (F × F → F) where
  toFun p c := p.1 c.1 + p.2 * c.2
  map_add' p q := by funext c; simp; ring
  map_smul' a p := by funext c; simp; ring

lemma polyL_inj : Function.Injective (polyL (F := F)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨w, t⟩ h
  have h0 : ∀ a, w a = 0 := fun a => by simpa [polyL] using congrFun h (a, 0)
  have h1 : t = 0 := by
    have := congrFun h (0, 1)
    simpa [polyL, h0] using this
  ext a <;> simp [h0, h1]

lemma graphMat_rank_poly {m : ℕ} (f : Fin m → F → F) (hf : ∀ i, ∑ x, f i x = 0) :
    (graphMat f).rank + (Fintype.card F + 1) ≤ Fintype.card F * Fintype.card F + 1 := by
  have hV : finrank F ((F → F) × F) = Fintype.card F + 1 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have h := rank_add_le (graphMat f) polyL polyL_inj ?_
  · rw [hV, Fintype.card_prod] at h; exact h
  · have hsub : LinearMap.range ((graphMat f).mulVecLin ∘ₗ polyL) ≤
        Submodule.span F ({fun _ => (1 : F)} : Set (Fin m → F)) := by
      rintro _ ⟨⟨w, t⟩, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨∑ a, w a, ?_⟩
      funext i
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, graphMat_mulVec]
      simp [polyL, Finset.sum_add_distrib, ← Finset.mul_sum, hf i]
    calc finrank F (LinearMap.range ((graphMat f).mulVecLin ∘ₗ polyL))
        ≤ finrank F (Submodule.span F ({fun _ => (1 : F)} : Set (Fin m → F))) :=
          Submodule.finrank_mono hsub
      _ ≤ ({fun _ => (1 : F)} : Set (Fin m → F)).toFinset.card := finrank_span_le_card _
      _ = 1 := by simp

theorem poly_rank' {d m : ℕ}
    (hd : d + 2 ≤ Fintype.card F) (w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) :
    (incidence F (polySamples F d m w)).rank < Fintype.card F ^ 2 - Fintype.card F + 1 := by
  have e : polySamples F d m w = fun i => permGraph F w.1 (evalCoeffs F (w.2 i)) := rfl
  rw [e, rank_incidence_perm]
  have h := graphMat_rank_poly (fun i => evalCoeffs F (w.2 i)) (fun i => sum_evalCoeffs hd _)
  have hq : Fintype.card F ^ 2 = Fintype.card F * Fintype.card F := sq _
  rw [hq]
  have : Fintype.card F ≤ Fintype.card F * Fintype.card F := Nat.le_mul_self _
  omega

end CityToy

open CityToy in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {d m : ℕ}
    (hd : d + 2 ≤ Fintype.card F) (w : Equiv.Perm (F × F) × (Fin m → Fin (d + 1) → F)) :
    (incidence F (polySamples F d m w)).rank < Fintype.card F ^ 2 - Fintype.card F + 1 :=
  poly_rank' hd w
