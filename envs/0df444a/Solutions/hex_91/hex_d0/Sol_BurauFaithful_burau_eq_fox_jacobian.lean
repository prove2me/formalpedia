-- Prove2me | solution 1 for BurauFaithful.burau_eq_fox_jacobian
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:07:21.207496+00:00
-- url     : https://prove2.me/submissions/caebb189-37fa-40e8-b7c1-063e6546cb66

import Definitions.hex_21.hex_d8.Def_BurauFaithful_FoxCalculus
import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau
import Definitions.hex_d8.hex_29.Def_BraidsLinksMCG_ArtinEndo

open BurauFaithful BraidsLinksMCG LaurentPolynomial

namespace FoxJacAux

/-- Exponent sum of a word. -/
noncomputable def ex (n : ℕ) (w : FreeGroup (Fin n)) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun _ : Fin n => Multiplicative.ofAdd (1 : ℤ)) w)

lemma ex_one (n : ℕ) : ex n 1 = 0 := by simp [ex]
lemma ex_of (n : ℕ) (k : Fin n) : ex n (FreeGroup.of k) = 1 := by simp [ex]
lemma ex_mul (n : ℕ) (x y : FreeGroup (Fin n)) : ex n (x * y) = ex n x + ex n y := by
  simp [ex]
lemma ex_inv (n : ℕ) (x : FreeGroup (Fin n)) : ex n x⁻¹ = - ex n x := by simp [ex]

lemma foxHom_val (n : ℕ) (j : Fin n) (w : FreeGroup (Fin n)) :
    ((foxHom n j w : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ) :
      Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) = !![T (ex n w), foxAb n j w; 0, 1] := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    ext a b; fin_cases a <;> fin_cases b <;> simp [foxAb, ex]
  | of k =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [foxAb, ex, foxHom, foxGen, foxGenMatrix]
  | inv_of k _ =>
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [foxAb, ex, foxHom, foxGen, foxGenMatrixInv, Units.inv_mk]
  | mul x y hx hy =>
    have hxy : ((foxHom n j (x * y) : (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ˣ) :
        Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
        !![T (ex n x), foxAb n j x; 0, 1] * !![T (ex n y), foxAb n j y; 0, 1] := by
      rw [map_mul, Units.val_mul, hx, hy]
    have h01 : foxAb n j (x * y) = foxAb n j x + T (ex n x) * foxAb n j y := by
      have := congrFun (congrFun hxy 0) 1
      simp only [foxAb] at this ⊢
      rw [this]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hxy, h01, ex_mul, T_add, Matrix.mul_fin_two]
    simp only [mul_zero, add_zero, mul_one, zero_mul, zero_add]
    rw [add_comm (T (ex n x) * foxAb n j y)]

lemma foxAb_mul (n : ℕ) (j : Fin n) (x y : FreeGroup (Fin n)) :
    foxAb n j (x * y) = foxAb n j x + T (ex n x) * foxAb n j y := by
  have h := congrFun (congrFun (foxHom_val n j (x * y)) 0) 1
  rw [map_mul, Units.val_mul, foxHom_val, foxHom_val] at h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h
  rw [← h]; ring

lemma foxAb_one (n : ℕ) (j : Fin n) : foxAb n j 1 = 0 := by simp [foxAb]

lemma foxAb_of (n : ℕ) (j k : Fin n) :
    foxAb n j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxAb, foxHom, foxGen, foxGenMatrix]

lemma foxAb_inv (n : ℕ) (j : Fin n) (x : FreeGroup (Fin n)) :
    foxAb n j x⁻¹ = -(T (- ex n x) * foxAb n j x) := by
  have h := foxAb_mul n j x⁻¹ x
  rw [inv_mul_cancel, foxAb_one, ex_inv] at h
  linear_combination -h

/-- Fox chain rule for degree-preserving endomorphisms. -/
lemma ex_comp (n : ℕ) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ k, ex n (φ (FreeGroup.of k)) = 1) (w : FreeGroup (Fin n)) :
    ex n (φ w) = ex n w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [ex_one]
  | of k => rw [hφ, ex_of]
  | inv_of k _ => rw [map_inv, ex_inv, ex_inv, hφ, ex_of]
  | mul x y hx hy => rw [map_mul, ex_mul, ex_mul, hx, hy]

lemma chain (n : ℕ) (φ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (hφ : ∀ k, ex n (φ (FreeGroup.of k)) = 1) (j : Fin n) (w : FreeGroup (Fin n)) :
    foxAb n j (φ w) = ∑ k, foxAb n k w * foxAb n j (φ (FreeGroup.of k)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [foxAb_one]
  | of i => simp [foxAb_of]
  | inv_of i _ =>
    rw [map_inv, foxAb_inv, hφ]
    simp only [foxAb_inv, foxAb_of, ex_of]
    simp
  | mul x y hx hy =>
    rw [map_mul, foxAb_mul, ex_comp n φ hφ, hx, hy]
    simp only [foxAb_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma artin_of (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    artinEndo n i (FreeGroup.of k) =
      if k = strandIdx i then
        FreeGroup.of (strandIdx i) * FreeGroup.of (strandIdxSucc i) *
          (FreeGroup.of (strandIdx i))⁻¹
      else if k = strandIdxSucc i then FreeGroup.of (strandIdx i)
      else FreeGroup.of k := by
  simp [artinEndo]

lemma ex_artin (n : ℕ) (i : Fin (n - 1)) (k : Fin n) :
    ex n (artinEndo n i (FreeGroup.of k)) = 1 := by
  rw [artin_of]; split_ifs <;> simp [ex_mul, ex_inv, ex_of]

lemma fox_artin (n : ℕ) (i : Fin (n - 1)) (k j : Fin n) :
    foxAb n j (artinEndo n i (FreeGroup.of k)) = burauMatrix i k j := by
  have h2 : (T 1 : LaurentPolynomial ℤ) * T 1 * T (-1) = T 1 := by
    rw [← T_add, ← T_add]; norm_num
  have hlo : ((strandIdx i : Fin n) : ℕ) = i := rfl
  have hhi : ((strandIdxSucc i : Fin n) : ℕ) = i + 1 := rfl
  rw [artin_of, burauMatrix_apply]
  by_cases hk1 : k = strandIdx i
  · rw [if_pos hk1]
    have hk : (k : ℕ) = i := by rw [hk1]; rfl
    rw [foxAb_mul, foxAb_mul, foxAb_inv, foxAb_of, foxAb_of, ex_mul, ex_of, ex_of]
    simp only [Fin.ext_iff, hlo, hhi, hk]
    rw [show ((1 : ℤ) + 1) = 1 + 1 from rfl, T_add]
    split_ifs <;> first | (exfalso; omega) | (linear_combination (-1 : LaurentPolynomial ℤ) * h2) | ring_nf
  · rw [if_neg hk1]
    have hk' : (k : ℕ) ≠ i := fun h => hk1 (Fin.ext (by rw [h]; rfl))
    by_cases hk2 : k = strandIdxSucc i
    · rw [if_pos hk2, foxAb_of]
      have hk : (k : ℕ) = i + 1 := by rw [hk2]; rfl
      simp only [Fin.ext_iff, hlo, hk]
      split_ifs <;> first | (exfalso; omega) | ring
    · rw [if_neg hk2, foxAb_of]
      have hk'' : (k : ℕ) ≠ i + 1 := fun h => hk2 (Fin.ext (by rw [h]; rfl))
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | ring

lemma burauRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    burauRep n (sigma i) = burauGen i :=
  PresentedGroup.toGroup.of _

lemma burauGen_val {n : ℕ} (i : Fin (n - 1)) :
    ((burauGen i : GL (Fin n) (LaurentPolynomial ℤ)) : Matrix (Fin n) (Fin n) _) =
      burauMatrix i :=
  rfl

end FoxJacAux

open FoxJacAux in
theorem solution (n : ℕ)
    (R : ArtinBraidGroup n →* (Monoid.End (FreeGroup (Fin n)))ᵐᵒᵖ)
    (hR : ∀ i : Fin (n - 1), (R (sigma i)).unop = artinEndo n i)
    (Φ : ArtinBraidGroup n) (a b : Fin n) :
    ((burauRep n Φ : GL (Fin n) (LaurentPolynomial ℤ)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) a b =
      foxAb n b ((R Φ).unop (FreeGroup.of a)) := by
  -- one step of multiplication on the right by a generator
  have stepJ : ∀ (Ψ : ArtinBraidGroup n) (i : Fin (n - 1)) (a b : Fin n),
      foxAb n b ((R (Ψ * sigma i)).unop (FreeGroup.of a)) =
        ∑ k, foxAb n k ((R Ψ).unop (FreeGroup.of a)) * burauMatrix i k b := by
    intro Ψ i a b
    rw [map_mul, MulOpposite.unop_mul, hR]
    change foxAb n b (artinEndo n i ((R Ψ).unop (FreeGroup.of a))) = _
    rw [chain n (artinEndo n i) (ex_artin n i)]
    simp only [fox_artin]
  have stepB : ∀ (Ψ : ArtinBraidGroup n) (i : Fin (n - 1)) (a b : Fin n),
      ((burauRep n (Ψ * sigma i) : GL (Fin n) (LaurentPolynomial ℤ)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) a b =
        ∑ k, ((burauRep n Ψ : GL (Fin n) (LaurentPolynomial ℤ)) :
          Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) a k * burauMatrix i k b := by
    intro Ψ i a b
    rw [map_mul, Units.val_mul, burauRep_sigma, burauGen_val, Matrix.mul_apply]
  have hg : Φ ∈ Subgroup.closure
      (Set.range (PresentedGroup.of : Fin (n - 1) → ArtinBraidGroup n)) := by
    rw [PresentedGroup.closure_range_of]; trivial
  revert a b
  induction hg using Subgroup.closure_induction_right with
  | one =>
    intro a b
    rw [map_one, map_one, MulOpposite.unop_one]
    change _ = foxAb n b (FreeGroup.of a)
    rw [foxAb_of, Units.val_one, Matrix.one_apply]
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    intro a b
    have := stepJ x i a b
    have h2 := stepB x i a b
    change _ = foxAb n b ((R (x * sigma i)).unop (FreeGroup.of a))
    change ((burauRep n (x * sigma i) : GL (Fin n) (LaurentPolynomial ℤ)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) a b = _
    rw [this, h2]
    simp only [ih]
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    set Ψ : ArtinBraidGroup n := x * (sigma i)⁻¹ with hΨ
    have hx : Ψ * sigma i = x := by rw [hΨ, inv_mul_cancel_right]
    let M1 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
      Matrix.of fun a b => foxAb n b ((R Ψ).unop (FreeGroup.of a))
    let M2 : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) :=
      ((burauRep n Ψ : GL (Fin n) (LaurentPolynomial ℤ)) :
        Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ))
    have hM : M1 * burauMatrix i = M2 * burauMatrix i := by
      ext a b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      have h1 := stepJ Ψ i a b
      have h2 := stepB Ψ i a b
      rw [hx] at h1 h2
      rw [← ih a b] at h1
      simp only [M1, M2, Matrix.of_apply]
      rw [← h1, h2]
    have hM' : M1 = M2 := by
      have := congrArg (fun M => M * burauMatrixInv i) hM
      simp only [Matrix.mul_assoc, burauMatrix_mul_inv, Matrix.mul_one] at this
      exact this
    intro a b
    have := congrFun (congrFun hM' a) b
    simp only [M1, M2, Matrix.of_apply] at this
    exact this.symm
