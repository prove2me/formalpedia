-- Prove2me | solution 1 for AntiSymCheap.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:49:10.839661+00:00
-- url     : https://prove2.me/submissions/2227035c-f7a2-49a1-b76e-c15a9aba049f

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic

open scoped Matrix BigOperators
open QAlgorithms.Schur

namespace AntiSymCheapAux
open AntiSymCheap

lemma permOp_mul (d n : ℕ) (σ ρ : Equiv.Perm (Fin n)) :
    permOp d n σ * permOp d n ρ = permOp d n (σ * ρ) := by
  ext y x
  simp only [permOp, tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma permOp_one (d n : ℕ) : permOp d n 1 = 1 := by
  ext y x
  rfl

lemma signC_swap_mul {n : ℕ} {i j : Fin n} (h : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    signC (Equiv.swap i j * σ) = -signC σ := by
  simp [signC, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]

lemma signC_mul_swap {n : ℕ} {i j : Fin n} (h : i ≠ j) (σ : Equiv.Perm (Fin n)) :
    signC (σ * Equiv.swap i j) = -signC σ := by
  simp [signC, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h]

lemma card_firstK {n k : ℕ} (hk : k ≤ n) : (firstK n k).card = k := by
  unfold firstK
  rw [Fin.card_filter_val_lt]
  omega

lemma mem_firstK {n k : ℕ} (i : Fin n) : i ∈ firstK n k ↔ i.val < k := by
  simp [firstK]

lemma mem_fixingOutside {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ fixingOutside S ↔ ∀ i, i ∉ S → σ i = i := by
  simp [fixingOutside]

/-- `firstK n (k+1) = insert k (firstK n k)`. -/
lemma firstK_succ {n k : ℕ} (hk : k < n) :
    firstK n (k + 1) = insert ⟨k, hk⟩ (firstK n k) := by
  ext i
  simp only [mem_firstK, Finset.mem_insert, Fin.ext_iff]
  omega

lemma not_mem_firstK_self {n k : ℕ} (hk : k < n) : (⟨k, hk⟩ : Fin n) ∉ firstK n k := by
  simp [mem_firstK]

/-- Left coset decomposition: `S_{k+1} = ⋃_{j ≤ k} (j k) S_k`. -/
lemma sum_fixing_succ_left {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k < n)
    (f : Equiv.Perm (Fin n) → M) :
    ∑ τ ∈ fixingOutside (firstK n (k + 1)), f τ =
      ∑ j ∈ firstK n (k + 1), ∑ σ ∈ fixingOutside (firstK n k),
        f (Equiv.swap j ⟨k, hk⟩ * σ) := by
  set K : Fin n := ⟨k, hk⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ => τ K) (t := firstK n (k + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjK : j.val ≤ k := by rw [mem_firstK] at hj; omega
    refine Finset.sum_nbij' (fun τ => Equiv.swap j K * τ) (fun σ => Equiv.swap j K * σ)
      ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [Finset.mem_filter, mem_fixingOutside] at hτ ⊢
      obtain ⟨hτ, hτK⟩ := hτ
      intro i hi
      rw [mem_firstK] at hi
      by_cases hiK : i = K
      · subst hiK; simp [hτK]
      · have hi' : i ∉ firstK n (k + 1) := by
          rw [mem_firstK]; intro h; apply hiK; ext; simp [K]; omega
        rw [Equiv.Perm.mul_apply, hτ i hi']
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; subst h; exact hi' hj
        · exact hiK
    · intro σ hσ
      simp only [Finset.mem_filter, mem_fixingOutside] at hσ ⊢
      have hσK : σ K = K := hσ K (not_mem_firstK_self hk)
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i ∉ firstK n k := by
          rw [mem_firstK] at hi ⊢; omega
        have hiK : i ≠ K := by
          intro h; subst h; rw [mem_firstK] at hi; simp [K] at hi
        have hij : i ≠ j := by intro h; subst h; exact hi hj
        rw [Equiv.Perm.mul_apply, hσ i hi', Equiv.swap_apply_of_ne_of_ne hij hiK]
      · rw [Equiv.Perm.mul_apply, hσK, Equiv.swap_apply_right]
    · intro τ _; simp [← mul_assoc]
    · intro σ _; simp [← mul_assoc]
    · intro τ _; simp [← mul_assoc]
  · intro τ hτ
    rw [mem_fixingOutside] at hτ
    by_contra h
    have h1 := hτ (τ K) h
    have h2 : τ K = K := τ.injective h1
    rw [h2] at h
    exact h (by rw [mem_firstK]; simp [K])

/-- Right coset decomposition: `S_{k+1} = ⋃_{j ≤ k} S_k (j k)`. -/
lemma sum_fixing_succ_right {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k < n)
    (f : Equiv.Perm (Fin n) → M) :
    ∑ τ ∈ fixingOutside (firstK n (k + 1)), f τ =
      ∑ j ∈ firstK n (k + 1), ∑ σ ∈ fixingOutside (firstK n k),
        f (σ * Equiv.swap j ⟨k, hk⟩) := by
  have hinv : ∀ S : Finset (Fin n), ∀ g : Equiv.Perm (Fin n) → M,
      ∑ τ ∈ fixingOutside S, g τ = ∑ τ ∈ fixingOutside S, g τ⁻¹ := by
    intro S g
    refine Finset.sum_nbij' (fun τ => τ⁻¹) (fun τ => τ⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro τ hτ
      simp only [mem_fixingOutside] at hτ ⊢
      intro i hi
      rw [Equiv.Perm.inv_eq_iff_eq, hτ i hi]
    · intro τ hτ
      simp only [mem_fixingOutside] at hτ ⊢
      intro i hi
      rw [Equiv.Perm.inv_eq_iff_eq, hτ i hi]
    · intro τ _; simp
    · intro τ _; simp
    · intro τ _; simp
  rw [hinv, sum_fixing_succ_left hk]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hinv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [mul_inv_rev, Equiv.swap_inv]

/-- The unnormalised anti-symmetriser `Σ_{σ ∈ S_k} sgn σ P_σ`. -/
noncomputable def antiSum (d n k : ℕ) : Op d n :=
  ∑ σ ∈ fixingOutside (firstK n k), signC σ • permOp d n σ

lemma antiProj_eq {d n k : ℕ} (hk : k ≤ n) :
    antiProj d n k = ((k.factorial : ℂ)⁻¹) • antiSum d n k := by
  rw [antiProj, antiProjOn, card_firstK hk, antiSum]

lemma growth_left {d n k : ℕ} (hk : k < n) :
    (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, hk⟩) * antiSum d n k = antiSum d n (k + 1) := by
  rw [antiSum, antiSum, sum_fixing_succ_left hk, firstK_succ hk,
    Finset.sum_insert (not_mem_firstK_self hk), sub_mul, Finset.sum_mul, one_mul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ ⟨k, hk⟩ := by
    intro h; subst h; exact not_mem_firstK_self hk hi
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signC_swap_mul hne, ← permOp_mul, transOp, Matrix.mul_smul, neg_smul]

lemma growth_right {d n k : ℕ} (hk : k < n) :
    antiSum d n k * (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, hk⟩) = antiSum d n (k + 1) := by
  rw [antiSum, antiSum, sum_fixing_succ_right hk, firstK_succ hk,
    Finset.sum_insert (not_mem_firstK_self hk), mul_sub, Finset.mul_sum, mul_one,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [Equiv.swap_self, ← Equiv.Perm.one_def, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hne : i ≠ ⟨k, hk⟩ := by
    intro h; subst h; exact not_mem_firstK_self hk hi
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signC_mul_swap hne, ← permOp_mul, transOp, Matrix.smul_mul, neg_smul]

lemma factorial_scale (k : ℕ) :
    ((k.factorial : ℂ)⁻¹) = ((k + 1 : ℕ) : ℂ) * (((k + 1).factorial : ℂ)⁻¹) := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact_mod_cast Nat.succ_ne_zero k

end AntiSymCheapAux

open AntiSymCheap AntiSymCheapAux in
theorem solution (d n k : ℕ) (hk : k + 1 ≤ n) :
    (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, by omega⟩) * antiProj d n k =
        ((k + 1 : ℕ) : ℂ) • antiProj d n (k + 1) ∧
      antiProj d n k * (1 - ∑ i ∈ firstK n k, transOp d n i ⟨k, by omega⟩) =
        ((k + 1 : ℕ) : ℂ) • antiProj d n (k + 1) := by
  have hk' : k < n := by omega
  rw [antiProj_eq (by omega : k ≤ n), antiProj_eq hk, smul_smul, ← factorial_scale]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_smul, growth_left hk']
  · rw [Matrix.smul_mul, growth_right hk']
