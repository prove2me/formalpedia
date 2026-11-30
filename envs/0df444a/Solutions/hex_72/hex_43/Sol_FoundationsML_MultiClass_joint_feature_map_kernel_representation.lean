-- Prove2me | solution 1 for FoundationsML.MultiClass.joint_feature_map_kernel_representation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:32:27.829601+00:00
-- url     : https://prove2.me/submissions/2c2ee18d-77b1-4187-9206-f27c5eb5bc35

import Mathlib

open Finset

namespace TJKAux

lemma ind_and {A : Type*} [Fintype A] [DecidableEq A] (a b : A) :
    ∑ k : A, (if a = k ∧ b = k then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · rw [if_pos h, Finset.sum_eq_single a]
    · simp [h]
    · intro c _ hc; rw [if_neg]; rintro ⟨h1, _⟩; exact hc h1.symm
    · simp
  · rw [if_neg h]
    refine sum_eq_zero fun k _ => ?_
    rw [if_neg]; rintro ⟨h1, h2⟩; exact h (h1.trans h2.symm)

/-- Gram identity for sums of rank-one tensors indexed over a finite type `P`. -/
lemma gram {P : Type*} [Fintype P] (S S' : Finset ℕ) (a b : ℕ → P → ℝ) :
    ∑ p, (∑ t ∈ S, a t p) * (∑ s ∈ S', b s p) = ∑ t ∈ S, ∑ s ∈ S', ∑ p, a t p * b s p := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset P)) (t := S)]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm (s := (univ : Finset P)) (t := S')]

end TJKAux

open TJKAux

theorem solution {D K R : ℕ} (T T' : ℕ) (Φ Φ' : ℕ → Fin D → ℝ) (η : ℝ) (y y' : ℕ → Fin K)
    (w : Fin D × Fin R → ℝ) (φ : Fin D → ℝ) (Λ : Fin R → ℝ) :
    let Ψ : ℕ → (ℕ → Fin D → ℝ) → (ℕ → Fin K) → (Fin D × Fin K) ⊕ (Fin K × Fin K) → ℝ :=
      fun L F z => Sum.elim (fun p => ∑ t ∈ range L, F t p.1 * (if z t = p.2 then 1 else 0))
        (fun q => η * ∑ t ∈ range (L - 1), (if z t = q.1 ∧ z (t + 1) = q.2 then 1 else 0))
    -- Equation (14): the kernel form of the HMM joint feature map
    ∑ p, Ψ T Φ y p * Ψ T' Φ' y' p =
      ∑ t ∈ range T, ∑ s ∈ range T', (if y t = y' s then 1 else 0) * ∑ d, Φ t d * Φ' s d +
      η ^ 2 * ∑ t ∈ range (T - 1), ∑ s ∈ range (T' - 1),
        (if y t = y' s then 1 else 0) * (if y (t + 1) = y' (s + 1) then 1 else 0) ∧
    -- Proposition 22: the discriminant of `Φ ⊗ Λ` is a Λ-weighted sum of per-feature scores
    ∑ p : Fin D × Fin R, w p * (φ p.1 * Λ p.2) = ∑ r, Λ r * ∑ d, w (d, r) * φ d := by
  intro Ψ
  refine ⟨?_, ?_⟩
  · rw [Fintype.sum_sum_type]
    simp only [Ψ, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · rw [gram]
      refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      have : ∀ k : Fin K, Φ t d * (if y t = k then (1 : ℝ) else 0) * (Φ' s d * (if y' s = k then 1 else 0))
          = (Φ t d * Φ' s d) * (if y t = k ∧ y' s = k then 1 else 0) := by
        intro k; split_ifs <;> simp_all
      simp_rw [this]
      rw [← mul_sum, ind_and]; ring
    · simp_rw [mul_mul_mul_comm η, ← sq]
      rw [← mul_sum]
      congr 1
      rw [gram]
      refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
      rw [Fintype.sum_prod_type]
      have : ∀ k l : Fin K, (if y t = k ∧ y (t + 1) = l then (1 : ℝ) else 0) *
          (if y' s = k ∧ y' (s + 1) = l then 1 else 0) =
          (if y t = k ∧ y' s = k then 1 else 0) * (if y (t + 1) = l ∧ y' (s + 1) = l then 1 else 0) := by
        intro k l; split_ifs <;> simp_all
      simp_rw [this, ← sum_mul_sum, ind_and]
  · rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by ring
