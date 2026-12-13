-- Prove2me | solution 1 for MagicSquares.ehrhart_macdonald_birkhoff_pos
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:28:03.254295+00:00
-- url     : https://prove2.me/submissions/b6fbff35-546c-4e64-a929-fd52dbb0fab2

import Mathlib
import Definitions.hex_be.hex_2f.Def_MagicSquares
import Definitions.hex_f5.hex_9f.Def_MagicSquares_positiveInteriorCount
import Theorems.hex_32.hex_ea.Thm_MagicSquares_semi_magic_reciprocity
import Theorems.hex_c1.hex_93.Thm_MagicSquares_positive_shift_count
import Theorems.hex_58.hex_dd.Thm_MagicSquares_birkhoff_interior_count_eq_positive
import Theorems.hex_02.hex_7d.Thm_MagicSquares_birkhoff_ehrhart_small

open MagicSquares

/-- Parity of the sign: `(-1) ^ (k ^ 2) = (-1) ^ k` over `ℚ`. -/
lemma neg_one_pow_sq (k : ℕ) : (-1 : ℚ) ^ (k ^ 2) = (-1 : ℚ) ^ k := by
  rw [pow_two, pow_mul]
  rcases neg_one_pow_eq_or ℚ k with h | h
  · rw [h, one_pow]
  · simp [h]

/-- The large-shift case of the Birkhoff (Ehrhart–Macdonald) reciprocity statement. -/
lemma ehrhart_large (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : ∀ t : ℕ, p.eval (t : ℚ) = (semiMagicCount n t : ℚ)) (u : ℕ) :
    p.eval (-(((n + u : ℕ)) : ℚ)) =
      (-1 : ℚ) ^ ((n - 1) ^ 2) *
        (Set.ncard {M : Matrix (Fin n) (Fin n) ℚ |
          (∃ D, D ∈ doublyStochastic ℚ (Fin n) ∧ M = ((n + u : ℕ) : ℚ) • D) ∧
          ∀ i j, 0 < M i j ∧ ∃ k : ℕ, M i j = (k : ℚ)} : ℚ) := by
  -- reciprocity at the nonnegative integer `u`
  have hrec := semi_magic_reciprocity n hn p hp ((u : ℕ) : ℤ)
  -- cast bookkeeping: `-(n : ℤ) - u = -((n + u : ℕ) : ℤ)`
  have h2 : ((n + u : ℕ) : ℤ) = (n : ℤ) + ((u : ℕ) : ℤ) := by push_cast; ring
  have h3 : (-(n : ℤ) - ((u : ℕ) : ℤ) : ℤ) = -((n + u : ℕ) : ℤ) := by rw [h2]; ring
  have hcast : ((-(n : ℤ) - ((u : ℕ) : ℤ) : ℤ) : ℚ) = -(((n + u : ℕ)) : ℚ) := by
    rw [h3]; push_cast; ring
  have hu : p.eval ((((u : ℕ) : ℤ)) : ℚ) = (semiMagicCount n u : ℚ) := by
    have : ((((u : ℕ) : ℤ)) : ℚ) = (u : ℚ) := by push_cast; ring
    rw [this]; exact hp u
  rw [hcast, hu] at hrec
  -- replace the cardinality by the positive interior count and shift it down
  have hshift : positiveInteriorCount n (n + u) = semiMagicCount n u := by
    have h := positive_shift_count n (n + u) hn (Nat.le_add_right n u)
    have hsub : n + u - n = u := by omega
    rw [hsub] at h
    exact h
  rw [neg_one_pow_sq (n - 1), birkhoff_interior_count_eq_positive n hn (n + u), hshift]
  exact hrec

theorem solution (n : ℕ) (hn : 1 ≤ n) (p : Polynomial ℚ)
    (hp : ∀ t : ℕ, p.eval (t : ℚ) = (semiMagicCount n t : ℚ)) :
    ∀ t : ℕ, 1 ≤ t → p.eval (-(t : ℚ)) =
      (-1 : ℚ) ^ ((n - 1) ^ 2) *
        (Set.ncard {M : Matrix (Fin n) (Fin n) ℚ |
          (∃ D, D ∈ doublyStochastic ℚ (Fin n) ∧ M = (t : ℚ) • D) ∧
          ∀ i j, 0 < M i j ∧ ∃ k : ℕ, M i j = (k : ℚ)} : ℚ) := by
  intro t ht
  by_cases htn : t < n
  · exact birkhoff_ehrhart_small n hn p hp t ht htn
  · push Not at htn
    obtain ⟨u, rfl⟩ : ∃ u : ℕ, t = n + u := ⟨t - n, by omega⟩
    exact ehrhart_large n hn p hp u
