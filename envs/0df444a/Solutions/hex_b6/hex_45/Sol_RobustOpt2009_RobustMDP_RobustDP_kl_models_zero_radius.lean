-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.kl_models_zero_radius
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:04.115537+00:00
-- url     : https://prove2.me/submissions/9569f924-2cc5-4775-8113-9c32d4ed1b57

import Mathlib

lemma RDPKL0.term_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.lt_or_eq with hx | hx
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have h2 : Real.log (x / y) = - Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : x * (y / x - 1) = y - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
  · subst hx; simp; linarith

lemma RDPKL0.term_eq (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (h : x * Real.log (x / y) ≤ x - y) : x = y := by
  rcases hx.lt_or_eq with hx | hx
  · by_contra hne
    have hne' : y / x ≠ 1 := by
      intro h'; rw [div_eq_one_iff_eq hx.ne'] at h'; exact hne h'.symm
    have h1 : Real.log (y / x) < y / x - 1 := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne'
    have h2 : Real.log (x / y) = - Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [h2] at h
    have h3 : x * (y / x - 1) = y - x := by field_simp
    nlinarith [mul_lt_mul_of_pos_left h1 hx]
  · subst hx; simp at h; linarith

/-- If `f ≤ g` termwise, `∑ g ≤ ∑ f`, then `f = g` termwise. -/
lemma RDPKL0.sum_tight {n : ℕ} (f g : Fin n → ℝ) (hle : ∀ j, f j ≤ g j)
    (hs : ∑ j, g j ≤ ∑ j, f j) : ∀ j, g j ≤ f j := by
  have heq : ∑ j, f j = ∑ j, g j := le_antisymm (Finset.sum_le_sum fun j _ => hle j) hs
  have := (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) => hle j)).mp heq
  exact fun j => (this j (Finset.mem_univ j)).symm.le

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) :
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, q j * Real.log (q j / p j) ≤ 0 ∧
        ∀ j, 0 < p j} = {q} ∧
    {p : Fin n → ℝ | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ 0} = {q} := by
  have hself : ∀ j, q j * Real.log (q j / q j) = 0 := fun j => by
    rw [div_self (hqpos j).ne', Real.log_one, mul_zero]
  constructor
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hL, hpos⟩
      have hlow : ∀ j, q j - p j ≤ q j * Real.log (q j / p j) := fun j =>
        RDPKL0.term_ge (q j) (p j) (hqpos j).le (hpos j)
      have hsum : ∑ j, q j * Real.log (q j / p j) ≤ ∑ j, (q j - p j) := by
        rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]; exact hL
      have := RDPKL0.sum_tight _ _ hlow hsum
      funext j
      exact (RDPKL0.term_eq (q j) (p j) (hqpos j).le (hpos j) (this j)).symm
    · rintro rfl
      refine ⟨hq, ?_, hqpos⟩
      simp only [hself, Finset.sum_const_zero, le_refl]
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hD⟩
      have hlow : ∀ j, p j - q j ≤ p j * Real.log (p j / q j) := fun j =>
        RDPKL0.term_ge (p j) (q j) (hp.1 j) (hqpos j)
      have hsum : ∑ j, p j * Real.log (p j / q j) ≤ ∑ j, (p j - q j) := by
        rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]; exact hD
      have := RDPKL0.sum_tight _ _ hlow hsum
      funext j
      exact RDPKL0.term_eq (p j) (q j) (hp.1 j) (hqpos j) (this j)
    · rintro rfl
      refine ⟨hq, ?_⟩
      simp only [hself, Finset.sum_const_zero, le_refl]
