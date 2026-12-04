-- Prove2me | solution 1 for LefebvreLemmas.geo_unit_vectors_simplex_bound
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:52:37.959091+00:00
-- url     : https://prove2.me/submissions/2ac45e39-1780-4ff8-b6b5-258be630da10

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u

theorem solution {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (hn : 2 ≤ n) (u : Fin n → E) (hu : ∀ i, ‖u i‖ = 1) :
    ∃ i j, i ≠ j ∧ -1 / ((n : ℝ) - 1) ≤ ⟪u i, u j⟫ := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h0 : 0 ≤ ‖∑ i, u i‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
  simp_rw [inner_sum] at h0
  have hrow : ∀ i, ∑ j, ⟪u i, u j⟫ < 1 + ((n : ℝ) - 1) * (-1 / ((n : ℝ) - 1)) := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), real_inner_self_eq_norm_sq, hu i,
      one_pow]
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hne : (Finset.univ.erase i).Nonempty := Finset.card_pos.1 (by omega)
    have h := Finset.sum_lt_sum_of_nonempty hne
      (fun j hj => hcon i j (Finset.ne_of_mem_erase hj).symm)
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i (_ : i ∈ Finset.univ) => hrow i)
  have hz : (1 : ℝ) + ((n : ℝ) - 1) * (-1 / ((n : ℝ) - 1)) = 0 := by
    field_simp
    ring
  rw [hz, Finset.sum_const_zero] at hlt
  linarith
