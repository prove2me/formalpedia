-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a129833
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:02.205964+00:00
-- url     : https://prove2.me/submissions/ab3c9fad-6329-4203-aaf6-27bee163d46f

import Mathlib
import Definitions.hex_fd.hex_cc.Def_Sublemma_Rem_oeis_a129833

set_option autoImplicit false

open Problem

open Problem

lemma ch_down (N k : ℕ) : (N.choose k : ℚ) = (N + 1).choose k * ((N + 1 : ℚ) - k) / (N + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt k (N + 1) with h | h
  · rw [← Nat.cast_succ, ← Nat.cast_sub h]; exact_mod_cast Nat.choose_mul_succ_eq N k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < k)]

lemma ch_next (N k : ℕ) : (N.choose (k + 1) : ℚ) = N.choose k * ((N : ℚ) - k) / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  rcases le_or_gt k N with h | h
  · rw [← Nat.cast_sub h, ← Nat.cast_succ]; exact_mod_cast Nat.choose_succ_right_eq N k
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : N < k + 1)]

lemma ch_up (N k : ℕ) : ((N + 1).choose (k + 1) : ℚ) = (N + 1 : ℚ) * N.choose k / (k + 1) := by
  rw [eq_div_iff (by positivity)]
  exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm

noncomputable def Fq (m k : ℕ) : ℚ := (m + 1).choose (k + 1) * m.choose k * (k.factorial : ℚ)
noncomputable def GG (m k : ℕ) : ℚ := (-(k:ℚ)^5*m^2 - 4*k^5*m - 2*k^5 + 4*k^4*m^3 + 24*k^4*m^2 + 40*k^4*m + 16*k^4 - 5*k^3*m^4 - 38*k^3*m^3 - 97*k^3*m^2 - 100*k^3*m - 43*k^3 + 2*k^2*m^5 + 15*k^2*m^4 + 32*k^2*m^3 + 9*k^2*m^2 - 10*k^2*m + 26*k^2 + 2*k*m^5 + 20*k*m^4 + 74*k*m^3 + 131*k*m^2 + 134*k*m + 87*k) / ((m + 3)^2*(m + 4)) * Fq (m + 3) k

lemma term (m k : ℕ) :
    (-(m + 1 : ℚ)*(m + 2)^2*(m^2 + 4*m + 2)) * Fq m k + ((m + 2 : ℚ)*(m + 3)*(m^3 + 7*m^2 + 13*m + 1)) * Fq (m + 1) k + (-(m + 3 : ℚ)*(2*m^3 + 13*m^2 + 18*m - 6)) * Fq (m + 2) k + ((m + 4 : ℚ)*(m^2 + 2*m - 1)) * Fq (m + 3) k
    = GG m (k + 1) - GG m k := by
  unfold GG Fq
  rw [show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl]
  rw [ch_next (m + 3 + 1) (k + 1), ch_up (m + 3) k, Nat.factorial_succ, ch_down (m + 1) (k + 1),
    ch_down (m + 2) (k + 1), ch_next (m + 3) k, ch_down m k, ch_down (m + 1) k, ch_down (m + 2) k]
  push_cast
  field_simp
  ring

lemma rec_S (m : ℕ) :
    (-(m + 1 : ℚ)*(m + 2)^2*(m^2 + 4*m + 2)) * a m + ((m + 2 : ℚ)*(m + 3)*(m^3 + 7*m^2 + 13*m + 1)) * a (m + 1) + (-(m + 3 : ℚ)*(2*m^3 + 13*m^2 + 18*m - 6)) * a (m + 2) + ((m + 4 : ℚ)*(m^2 + 2*m - 1)) * a (m + 3) = 0 := by
  have e (i) (hi : i ≤ 3) : a (m + i) = ∑ k ∈ Finset.range (m + 4), Fq (m + i) k := by
    unfold a Fq; push_cast
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_
    simp [Nat.choose_eq_zero_of_lt (by simpa using hk : m + i < k)]
  rw [show a m = a (m + 0) from rfl, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [add_zero, Finset.mul_sum, ← Finset.sum_add_distrib, term, Finset.sum_range_sub]
  simp [GG, Fq]

theorem solution :
    (∀ n : ℕ, 5 ≤ n →
      (n + 1 : ℤ) * a n - (n : ℤ) * (2 * n + 5 : ℤ) * a (n - 1) +
        (n - 1 : ℤ) * ((n : ℤ) ^ 2 + 6 * n + 3) * a (n - 2) -
        (n - 2 : ℤ) * (3 * (n : ℤ) ^ 2 - 2) * a (n - 3) +
        (n - 2 : ℤ) * ((n : ℤ) - 3) * (3 * n - 4 : ℤ) * a (n - 4) -
        ((n : ℤ) - 4) * ((n : ℤ) - 3) ^ 2 * a (n - 5) = 0) ∧
    (∀ n : ℕ, 3 ≤ n →
      (n + 1 : ℤ) * ((n : ℤ) ^ 2 - 4 * n + 2) * a n -
        (n : ℤ) * (2 * (n : ℤ) ^ 3 - 5 * (n : ℤ) ^ 2 - 6 * n + 3) * a (n - 1) +
        (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) ^ 3 - 2 * (n : ℤ) ^ 2 - 2 * n - 2) * a (n - 2) -
        ((n : ℤ) - 2) * ((n : ℤ) ^ 2 - 2 * n - 1) * ((n : ℤ) - 1) ^ 2 * a (n - 3) = 0) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have h0 := rec_S m
    have h1 := rec_S (m + 1)
    have h2 := rec_S (m + 2)
    simp only [add_assoc, Nat.reduceAdd] at h1 h2
    simp only [Nat.add_sub_cancel_right, show m + 5 - 1 = m + 4 from rfl, show m + 5 - 2 = m + 3 from rfl, show m + 5 - 3 = m + 2 from rfl,
      show m + 5 - 4 = m + 1 from rfl]
    apply (Int.cast_injective (α := ℚ))
    push_cast at h1 h2 ⊢
    apply mul_left_cancel₀ (mul_ne_zero (by positivity : (m : ℚ) ^ 2 + 4 * m + 2 ≠ 0) (by positivity : (m : ℚ) ^ 2 + 6 * m + 7 ≠ 0))
    linear_combination ((m : ℚ) ^ 2 + 6 * m + 7) * h0 - (2 * (m : ℚ) ^ 2 + 10 * m + 7) * h1 + ((m : ℚ) ^ 2 + 4 * m + 2) * h2
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [show m + 3 - 1 = m + 2 from rfl, show m + 3 - 2 = m + 1 from rfl, Nat.add_sub_cancel_right]
    apply (Int.cast_injective (α := ℚ))
    push_cast
    linear_combination rec_S m
