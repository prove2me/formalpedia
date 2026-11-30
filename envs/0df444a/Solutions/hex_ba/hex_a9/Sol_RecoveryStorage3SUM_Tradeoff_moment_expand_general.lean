-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.moment_expand_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:32:49.052684+00:00
-- url     : https://prove2.me/submissions/0e572c18-a470-4e7c-8d13-456e5bf4542b

import Mathlib

set_option autoImplicit false

theorem solution (S : Finset (ℤ × ℤ)) (c : ℤ) (e : ℕ) :
    ∑ x ∈ S, (x.1 + x.2 - c) ^ e =
      ∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) * (-c) ^ (e - k) * ∑ x ∈ S, (x.1 + x.2) ^ k := by
  have h : ∀ s : ℤ, (s - c) ^ e =
      ∑ k ∈ Finset.range (e + 1), (e.choose k : ℤ) * (-c) ^ (e - k) * s ^ k := by
    intro s
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  simp_rw [h, Finset.mul_sum]
  exact Finset.sum_comm
