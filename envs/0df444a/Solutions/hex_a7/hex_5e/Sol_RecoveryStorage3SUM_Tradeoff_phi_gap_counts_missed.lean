-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.phi_gap_counts_missed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:59.634852+00:00
-- url     : https://prove2.me/submissions/5400e684-0926-4c82-80a4-6c5e2a147442

import Mathlib

set_option autoImplicit false

theorem solution (cls out : Finset (ℤ × ℤ)) (c : ℤ) (h : out ⊆ cls) :
    (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ) ≤
      ∑ x ∈ cls, (x.1 + x.2 - c) ^ 2 - ∑ x ∈ out, (x.1 + x.2 - c) ^ 2 := by
  rw [← Finset.sum_sdiff h, add_sub_cancel_right]
  calc (((cls \ out).filter (fun x => x.1 + x.2 ≠ c)).card : ℤ)
      = ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (1 : ℤ) := by simp
    _ ≤ ∑ x ∈ (cls \ out).filter (fun x => x.1 + x.2 ≠ c), (x.1 + x.2 - c) ^ 2 := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        have hne : x.1 + x.2 - c ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hx).2
        have : 0 < (x.1 + x.2 - c) ^ 2 := by positivity
        omega
    _ ≤ ∑ x ∈ cls \ out, (x.1 + x.2 - c) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
