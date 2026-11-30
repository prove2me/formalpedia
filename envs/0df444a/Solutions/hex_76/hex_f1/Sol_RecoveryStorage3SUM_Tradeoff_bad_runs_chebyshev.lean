-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.bad_runs_chebyshev
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:56:17.562901+00:00
-- url     : https://prove2.me/submissions/085adb5b-e5ad-42a4-b4e5-5071cc6f1e29

import Theorems.hex_6d.hex_d3.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_variance

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (J : ℕ) (hJ : 2 ≤ J) (S Bad : Finset α)
    (hB : Bad ⊆ S) (hS : 0 < S.card) (t : ℝ) (ht : 0 < t) :
    t ^ 2 * (((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => t ≤ |((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)|)).card : ℝ) ≤
      J * ((Bad.card : ℝ) / S.card) * (1 - (Bad.card : ℝ) / S.card) * (S.card : ℝ) ^ J := by
  rw [← bad_runs_variance J hJ S Bad hB hS, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  calc _ ≤ ∑ f ∈ (Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => t ≤ |((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)|),
        (((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
          J * ((Bad.card : ℝ) / S.card)) ^ 2 := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        have h := (Finset.mem_filter.mp hf).2
        calc t ^ 2 ≤ |((Finset.univ.filter (fun j => f j ∈ Bad)).card : ℝ) -
              J * ((Bad.card : ℝ) / S.card)| ^ 2 := pow_le_pow_left₀ ht.le h 2
          _ = _ := sq_abs _
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => sq_nonneg _)
