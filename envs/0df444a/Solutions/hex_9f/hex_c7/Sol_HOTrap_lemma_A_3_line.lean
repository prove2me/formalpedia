-- Prove2me | solution 1 for HOTrap.lemma_A_3_line
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:01:37.497136+00:00
-- url     : https://prove2.me/submissions/e058463f-9612-45f5-83e9-8c25234b92dc

import Mathlib

open Finset

theorem solution (m : ℕ) (β M : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hM : 0 ≤ M) (h : ℝ → ℝ)
    (hh : ContDiff ℝ m h) (a t : ℝ)
    (hH : ∀ x ∈ Set.uIcc a t, |iteratedDeriv m h x - iteratedDeriv m h a| ≤ M * |x - a| ^ β) :
    |h t - ∑ k ∈ Finset.range (m + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)| ≤
      M * |t - a| ^ ((m : ℝ) + β) / (m.factorial : ℝ) := by
  by_cases hta : t = a
  · subst hta
    have : ∑ k ∈ range (m + 1), iteratedDeriv k h t * (t - t) ^ k / (k.factorial : ℝ) = h t := by
      rw [sum_range_succ']
      simp
    rw [this, sub_self, abs_zero]
    positivity
  have hne : a ≠ t := fun e => hta e.symm
  have hpos : 0 < |t - a| := abs_pos.2 (sub_ne_zero.2 hta)
  cases m with
  | zero =>
    have := hH t Set.right_mem_uIcc
    simpa using this
  | succ n =>
    have hf : ContDiffOn ℝ (n + 1) h (Set.uIcc a t) := by
      have := hh.contDiffOn (s := Set.uIcc a t)
      exact_mod_cast this
    obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hf
    have hu : UniqueDiffOn ℝ (Set.uIcc a t) := uniqueDiffOn_uIcc hne
    have htay : taylorWithinEval h n (Set.uIcc a t) a t =
        ∑ k ∈ range (n + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ) := by
      rw [taylor_within_apply]
      refine sum_congr rfl (fun k hk => ?_)
      have hk' : k ≤ n + 1 := by have := mem_range.mp hk; omega
      rw [iteratedDerivWithin_eq_iteratedDeriv hu
        (hh.contDiffAt.of_le (by exact_mod_cast hk')) Set.left_mem_uIcc, smul_eq_mul]
      ring
    rw [htay] at heq
    have hξ' : ξ ∈ Set.uIcc a t := Set.uIoo_subset_uIcc_self hξ
    have hξa : |ξ - a| ≤ |t - a| := Set.abs_sub_left_of_mem_uIcc hξ'
    have key : h t - ∑ k ∈ range (n + 1 + 1), iteratedDeriv k h a * (t - a) ^ k / (k.factorial : ℝ)
        = (iteratedDeriv (n + 1) h ξ - iteratedDeriv (n + 1) h a) * (t - a) ^ (n + 1)
          / ((n + 1).factorial : ℝ) := by
      rw [sum_range_succ, ← sub_sub, heq]; ring
    rw [key, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    have hfac : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    rw [div_le_div_iff_of_pos_right hfac]
    have e : |t - a| ^ (((n + 1 : ℕ) : ℝ) + β) = |t - a| ^ β * |t - a| ^ (n + 1) := by
      rw [Real.rpow_add hpos, Real.rpow_natCast, mul_comm]
    rw [e, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc _ ≤ M * |ξ - a| ^ β := hH ξ hξ'
      _ ≤ M * |t - a| ^ β := by
        gcongr
