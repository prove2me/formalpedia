-- Prove2me | solution 1 for BinomialEntropy.sum_choose_le_exp_binEntropy
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:31:14.522481+00:00
-- url     : https://prove2.me/submissions/366891e6-c007-4f82-89e4-f63ac4d6a1b2

import Mathlib

open Finset

theorem solution (n m : ℕ) (hm : 2 * m ≤ n) :
    (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ))
      ≤ Real.exp ((n : ℝ) * Real.binEntropy ((m : ℝ) / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : m = 0 := by omega
    subst this
    simp
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp
  have hmn : m ≤ n := by omega
  have hn' : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
  set d : ℝ := (m : ℝ) / (n : ℝ) with hd
  have hd0 : 0 < d := div_pos (by exact_mod_cast hm0) hn'
  have hd2 : d ≤ 1 / 2 := by
    rw [hd, div_le_iff₀ hn']
    have : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
    linarith
  have hsub0 : 0 < 1 - d := by linarith
  have hdle : d ≤ 1 - d := by linarith
  -- the binomial theorem gives total mass one
  have hbin : ∑ k ∈ Finset.range (n + 1), d ^ k * (1 - d) ^ (n - k) * (n.choose k : ℝ) = 1 := by
    have h := add_pow d (1 - d) n
    simp only [add_sub_cancel, one_pow] at h
    exact h.symm
  -- each term with `k ≤ m` dominates the `k = m` term
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (n.choose k : ℝ) * (d ^ m * (1 - d) ^ (n - m))
        ≤ d ^ k * (1 - d) ^ (n - k) * (n.choose k : ℝ) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsplit1 : d ^ m = d ^ k * d ^ (m - k) := by
      rw [← pow_add]; congr 1; omega
    have hsplit2 : (1 - d) ^ (n - k) = (1 - d) ^ (n - m) * (1 - d) ^ (m - k) := by
      rw [← pow_add]; congr 1; omega
    have hpow : d ^ (m - k) ≤ (1 - d) ^ (m - k) :=
      pow_le_pow_left₀ hd0.le hdle _
    have hpos : (0:ℝ) ≤ (n.choose k : ℝ) := by positivity
    rw [hsplit1, hsplit2]
    have hd0' : (0:ℝ) ≤ d ^ k := by positivity
    have hs0' : (0:ℝ) ≤ (1 - d) ^ (n - m) := by positivity
    nlinarith [mul_nonneg hd0' hs0', mul_nonneg hpos (mul_nonneg hd0' hs0')]
  -- assemble
  have hkey : (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) * (d ^ m * (1 - d) ^ (n - m))
      ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ) * (d ^ m * (1 - d) ^ (n - m))
        ≤ ∑ k ∈ Finset.range (m + 1), d ^ k * (1 - d) ^ (n - k) * (n.choose k : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ k ∈ Finset.range (n + 1), d ^ k * (1 - d) ^ (n - k) * (n.choose k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro x hx
            simp only [Finset.mem_range] at hx ⊢
            omega
          · intro i _ _; positivity
      _ = 1 := hbin
  have hprodpos : (0:ℝ) < d ^ m * (1 - d) ^ (n - m) := by positivity
  -- identify the exponential with the inverse of that product
  have hexp : Real.exp ((n : ℝ) * Real.binEntropy d) = (d ^ m * (1 - d) ^ (n - m))⁻¹ := by
    have hnd : (n : ℝ) * d = (m : ℝ) := by
      rw [hd]; field_simp
    have hnd' : (n : ℝ) * (1 - d) = ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hmn, hd]
      field_simp
    rw [Real.binEntropy, mul_add, ← mul_assoc, ← mul_assoc, hnd, hnd',
      Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
      Real.exp_log (by positivity)]
    rw [inv_pow, inv_pow, ← mul_inv]
  rw [hexp]
  calc (∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ))
      = ((∑ k ∈ Finset.range (m + 1), (n.choose k : ℝ)) * (d ^ m * (1 - d) ^ (n - m)))
          / (d ^ m * (1 - d) ^ (n - m)) := by
        field_simp
    _ ≤ 1 / (d ^ m * (1 - d) ^ (n - m)) := by gcongr
    _ = (d ^ m * (1 - d) ^ (n - m))⁻¹ := one_div _
