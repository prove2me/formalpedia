-- Prove2me | solution 1 for HypercliqueCircuits.Circuits.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:43:40.414114+00:00
-- url     : https://prove2.me/submissions/79711d25-4daf-443e-b900-14f9d908c7f4

import Definitions.hex_4e.hex_56.Def_HypercliqueCircuits_Circuits_Transpose
import Definitions.hex_9b.hex_c1.Def_HypercliqueCircuits_Circuits_Machine


open HypercliqueCircuits.Circuits

theorem hc4_sum_factor_mul {q : ℕ} (b : BasisLabel q) (F : Fin q → Fin q → ℤ) :
    ∑ a : Fin q, ∑ c : Fin q, factor b a c * F a c =
      match b with
      | .inl h => F h h
      | .inr (s, p) => F p.val.1 p.val.2 + (if s then -1 else 1) * F p.val.2 p.val.1 := by
  rcases b with h | ⟨s, p⟩
  · simp only [factor, ite_mul, one_mul, zero_mul]
    simp [ite_and, Finset.sum_ite_eq']
  · simp only [factor, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib]
    simp [ite_and, Finset.sum_ite_eq']

theorem hc4_inner {q : ℕ} (b b' : BasisLabel q) :
    ∑ a : Fin q, ∑ c : Fin q, factor b a c * factor b' a c =
      if b = b' then (if offDiagonal b then 2 else 1) else 0 := by
  rw [hc4_sum_factor_mul]
  rcases b with h | ⟨s, p⟩ <;> rcases b' with h' | ⟨s', p'⟩
  · by_cases hh : h = h' <;> simp [factor, offDiagonal, hh]
  · obtain ⟨⟨a', c'⟩, hac'⟩ := p'
    simp only at hac'
    have e1 : ¬ (h = a' ∧ h = c') := fun ⟨x, y⟩ => by subst x y; omega
    have e2 : ¬ (h = c' ∧ h = a') := fun ⟨x, y⟩ => by subst x y; omega
    simp [factor, e1, e2]
  · obtain ⟨⟨a, c⟩, hac⟩ := p
    simp only at hac
    have e1 : ¬ (a = h' ∧ c = h') := fun ⟨x, y⟩ => by subst x y; omega
    have e2 : ¬ (c = h' ∧ a = h') := fun ⟨x, y⟩ => by subst x y; omega
    simp [factor, e1, e2]
  · obtain ⟨⟨a, c⟩, hac⟩ := p
    obtain ⟨⟨a', c'⟩, hac'⟩ := p'
    simp only at hac hac'
    have x1 : ¬ (a = c' ∧ c = a') := fun ⟨x, y⟩ => by subst x y; omega
    have x2 : ¬ (c = a' ∧ a = c') := fun ⟨x, y⟩ => by subst x y; omega
    by_cases e : a = a' ∧ c = c'
    · obtain ⟨rfl, rfl⟩ := e
      cases s <;> cases s' <;> simp [factor, offDiagonal, x1, x2]
    · have e' : ¬ (c = c' ∧ a = a') := fun ⟨x, y⟩ => e ⟨y, x⟩
      simp [factor, x1, x2, e, e']

theorem hc4_prod_sum {q d : ℕ} (g : Fin d → Fin q → Fin q → ℤ) :
    ∑ i : Digits q d, ∑ j : Digits q d, ∏ p, g p (i p) (j p) =
      ∏ p, ∑ a : Fin q, ∑ c : Fin q, g p a c := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.prod_sum]

theorem hc4_factor_swap {q : ℕ} (b : BasisLabel q) (a c : Fin q) :
    factor b c a = (if skew b then -1 else 1) * factor b a c := by
  rcases b with h | ⟨s, p⟩
  · simp [factor, skew, and_comm]
  · obtain ⟨⟨x, y⟩, hxy⟩ := p
    simp only at hxy
    have hne : x ≠ y := ne_of_lt hxy
    by_cases h1 : c = x ∧ a = y
    · obtain ⟨rfl, rfl⟩ := h1
      cases s <;> simp [factor, skew, hne, hne.symm]
    · by_cases h2 : a = x ∧ c = y
      · obtain ⟨rfl, rfl⟩ := h2
        cases s <;> simp [factor, skew, hne, hne.symm]
      · have h1' : ¬ (a = y ∧ c = x) := fun ⟨u, v⟩ => h1 ⟨v, u⟩
        have h2' : ¬ (c = y ∧ a = x) := fun ⟨u, v⟩ => h2 ⟨v, u⟩
        simp [factor, h1, h2, h1', h2']

theorem hc4_clause2 {q d : ℕ} (σ : Label q d) (p : Fin d) :
    applyOperator (tau {p}) (basisMatrix σ) =
      if skew (σ p) then -basisMatrix σ else basisMatrix σ := by
  ext i j
  have h : applyOperator (tau {p}) (basisMatrix σ) i j =
      basisMatrix σ (swapDigits {p} i j) (swapDigits {p} j i) := by
    simp [applyOperator, tau, ite_mul, Finset.sum_ite_eq']
  rw [h]
  have h2 : basisMatrix σ (swapDigits {p} i j) (swapDigits {p} j i) =
      (if skew (σ p) then -1 else 1) * basisMatrix σ i j := by
    simp only [basisMatrix, swapDigits]
    rw [show (if skew (σ p) then (-1 : ℤ) else 1) =
        ∏ r : Fin d, (if r = p then (if skew (σ r) then -1 else 1) else 1) by
      rw [Finset.prod_ite_eq']; simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : r = p
    · subst hr; simp only [Finset.mem_singleton, if_true]; rw [hc4_factor_swap]
    · simp [hr]
  rw [h2]
  split_ifs <;> simp

theorem solution (q d : ℕ) :
    (∀ σ σ' : Label q d, frobenius (basisMatrix σ) (basisMatrix σ') =
      if σ = σ' then (2 : ℤ) ^ uCount σ else 0) ∧
    (∀ (σ : Label q d) (p : Fin d), applyOperator (tau {p}) (basisMatrix σ) =
      if skew (σ p) then -basisMatrix σ else basisMatrix σ) ∧
    (∀ (σ : Label q d) (p : Fin d),
      basisMatrix σ - applyOperator (tau {p}) (basisMatrix σ) =
      if skew (σ p) then (2 : ℤ) • basisMatrix σ else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ σ'
    have h1 : frobenius (basisMatrix σ) (basisMatrix σ') =
        ∏ p, ∑ a : Fin q, ∑ c : Fin q, factor (σ p) a c * factor (σ' p) a c := by
      rw [← hc4_prod_sum]
      simp [HypercliqueCircuits.Circuits.frobenius, basisMatrix, Finset.prod_mul_distrib]
    rw [h1]
    simp_rw [hc4_inner]
    split_ifs with h
    · subst h
      simp [Finset.prod_ite, uCount]
    · obtain ⟨p, hp⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
  · exact hc4_clause2
  · intro σ p
    rw [hc4_clause2]
    split_ifs
    · rw [sub_neg_eq_add, two_smul]
    · rw [sub_self]
