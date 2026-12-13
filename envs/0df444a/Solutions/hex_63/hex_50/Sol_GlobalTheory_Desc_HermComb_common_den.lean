-- Prove2me | solution 1 for GlobalTheory.Desc.HermComb.common_den
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:39:27.221107+00:00
-- url     : https://prove2.me/submissions/4ad394cc-75d2-4f54-8721-0a6312847f36

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution (n r : ℕ) (c₀ : ℚ) (c : Fin r → ℚ) (M : Fin r → Matrix (Fin n) (Fin n) ℚ) : ∃ D : ℕ, 1 ≤ D ∧ (∃ m : ℤ, (D : ℚ) * c₀ = m) ∧ (∀ i, ∃ m : ℤ, (D : ℚ) * c i = m) ∧ ∀ i k l, ∃ m : ℤ, (D : ℚ) * M i k l = m := by
  have key : ∀ (q : ℚ) (D : ℕ), q.den ∣ D → ∃ m : ℤ, (D : ℚ) * q = m := by
    intro q D ⟨e, he⟩
    refine ⟨q.num * e, ?_⟩
    have := Rat.mul_den_eq_num q
    rw [he]; push_cast
    linear_combination (e : ℚ) * this
  refine ⟨c₀.den * (∏ i, (c i).den) * ∏ i, ∏ k, ∏ l, (M i k l).den, ?_, ?_, ?_, ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (by
      refine mul_ne_zero (mul_ne_zero c₀.den_nz ?_) ?_ <;>
      simp [Finset.prod_eq_zero_iff, Rat.den_nz])
  · apply key
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  · intro i; apply key
    exact (Finset.dvd_prod_of_mem (fun i => (c i).den) (Finset.mem_univ i)).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  · intro i k l; apply key
    have h1 := Finset.dvd_prod_of_mem (fun l => (M i k l).den) (Finset.mem_univ l)
    have h2 := h1.trans (Finset.dvd_prod_of_mem (fun k => ∏ l, (M i k l).den) (Finset.mem_univ k))
    have h3 := h2.trans (Finset.dvd_prod_of_mem (fun i => ∏ k, ∏ l, (M i k l).den) (Finset.mem_univ i))
    exact h3.trans (dvd_mul_left _ _)
