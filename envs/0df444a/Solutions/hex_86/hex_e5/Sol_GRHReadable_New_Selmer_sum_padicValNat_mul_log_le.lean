-- Prove2me | solution 1 for GRHReadable.New.Selmer.sum_padicValNat_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:08:56.305776+00:00
-- url     : https://prove2.me/submissions/480d82a2-69db-4881-90cc-a26ee757b285

import Mathlib

open Finset Real

theorem solution (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime) {a b : ℕ}
    (hab : a ≤ b) : ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [padicValNat_zero_right, Nat.cast_zero, zero_mul, Finset.sum_const_zero]
    exact Real.log_natCast_nonneg b
  have hdvd : (∏ l ∈ T, l ^ padicValNat l a) ∣ a := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro x hx y hy hxy
      exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow _ _ ((Nat.coprime_primes (hT x hx) (hT y hy)).mpr hxy))
    · intro l _; exact pow_padicValNat_dvd
  have hpos : ∀ l ∈ T, (0:ℝ) < (l:ℝ) ^ padicValNat l a := fun l hl =>
    pow_pos (by exact_mod_cast (hT l hl).pos) _
  have hle : ((∏ l ∈ T, l ^ padicValNat l a : ℕ) : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd ha hdvd).trans hab
  calc ∑ l ∈ T, (padicValNat l a : ℝ) * Real.log l
      = ∑ l ∈ T, Real.log ((l:ℝ) ^ padicValNat l a) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Real.log_pow]
    _ = Real.log (∏ l ∈ T, (l:ℝ) ^ padicValNat l a) := by
        rw [Real.log_prod]; intro l hl; exact (hpos l hl).ne'
    _ ≤ Real.log b := by
        apply Real.log_le_log (Finset.prod_pos hpos)
        exact_mod_cast hle
