-- Prove2me | solution 1 for SublinearPauli.Fidelity.loewner_tensor_power
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:34.544426+00:00
-- url     : https://prove2.me/submissions/c00221ca-b4fd-4185-8b43-dce2d81718e3

import Mathlib

open scoped MatrixOrder

lemma ltAux_factor {α : Type} [Fintype α] (M : Matrix α α ℝ) (h : M.PosSemidef) :
    ∃ A : Matrix α α ℝ, ∀ a b, M a b = ∑ k, A k a * A k b := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  refine ⟨B, fun a b => ?_⟩
  rw [hB, Matrix.mul_apply]
  simp [Matrix.star_apply]

lemma ltAux_swap3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (F : A → B → C → ℝ) :
    ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ a, ∑ b, F a b c := by
  calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, F a b c := Finset.sum_comm

lemma ltAux_prod_nonneg {α : Type} [Fintype α] {N : ℕ} (M : Fin N → Matrix α α ℝ)
    (h : ∀ j, (M j).PosSemidef) (v : (Fin N → α) → ℝ) :
    0 ≤ ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M j (Q j) (Q' j) := by
  choose A hA using fun j => ltAux_factor (M j) (h j)
  have hprod : ∀ Q Q' : Fin N → α, ∏ j, M j (Q j) (Q' j) =
      ∑ K : Fin N → α, (∏ j, A j (K j) (Q j)) * ∏ j, A j (K j) (Q' j) := by
    intro Q Q'
    simp_rw [hA]
    rw [Finset.prod_univ_sum]
    simp [Fintype.piFinset_univ, Finset.prod_mul_distrib]
  have e : ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M j (Q j) (Q' j) =
      ∑ K : Fin N → α, (∑ Q, v Q * ∏ j, A j (K j) (Q j)) ^ 2 := by
    simp_rw [hprod, Finset.mul_sum]
    rw [ltAux_swap3]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun Q' _ => ?_
    ring
  rw [e]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem solution {α : Type} [Fintype α] (M₁ M₂ : Matrix α α ℝ)
    (h₁ : M₁.PosSemidef) (h₂ : (M₂ - M₁).PosSemidef) (N : ℕ) (v : (Fin N → α) → ℝ) :
    ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₁ (Q j) (Q' j) ≤
      ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₂ (Q j) (Q' j) := by
  classical
  set D := M₂ - M₁ with hD
  have hM₂ : M₂.PosSemidef := by
    have : M₂ = M₁ + D := by rw [hD]; abel
    rw [this]; exact h₁.add h₂
  let fam : Fin N → Fin N → Matrix α α ℝ := fun i j =>
    if j < i then M₂ else if j = i then D else M₁
  have hfam : ∀ i j, (fam i j).PosSemidef := by
    intro i j
    simp only [fam]
    split_ifs
    · exact hM₂
    · exact h₂
    · exact h₁
  have hexp : ∀ Q Q' : Fin N → α, ∏ j, M₂ (Q j) (Q' j) =
      ∏ j, M₁ (Q j) (Q' j) + ∑ i, ∏ j, fam i j (Q j) (Q' j) := by
    intro Q Q'
    have h0 : ∀ j, M₂ (Q j) (Q' j) = M₁ (Q j) (Q' j) + D (Q j) (Q' j) := by
      intro j; simp [hD]
    simp_rw [h0]
    rw [Finset.prod_add_ordered]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.prod_filter, Finset.prod_filter]
    have hD1 : D (Q i) (Q' i) = ∏ j, (if j = i then D (Q j) (Q' j) else 1) := by
      rw [Finset.prod_ite_eq']; simp
    rw [hD1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [fam]
    rcases lt_trichotomy j i with hji | hji | hji
    · simp [hji, ne_of_lt hji, not_lt.2 hji.le, hD]
    · subst hji; simp
    · simp [hji, ne_of_gt hji, not_lt.2 hji.le]
  have hsum : ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₂ (Q j) (Q' j) =
      ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₁ (Q j) (Q' j) +
        ∑ i, ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, fam i j (Q j) (Q' j) := by
    simp_rw [hexp, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact ltAux_swap3 _
  rw [hsum]
  have : 0 ≤ ∑ i, ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, fam i j (Q j) (Q' j) :=
    Finset.sum_nonneg fun i _ => ltAux_prod_nonneg (fam i) (hfam i) v
  linarith
