-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.second_moment_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:45:50.216389+00:00
-- url     : https://prove2.me/submissions/c205b331-3589-4733-a225-50ff5e1ea95d

import Theorems.hex_b3.hex_bf.Thm_RecoveryStorage3SUM_Tradeoff_bad_runs_second_moment

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution {α : Type} [DecidableEq α] (J m : ℕ) (S Bad : Finset α) (hB : Bad ⊆ S) :
    m * (m - 1) * ((Fintype.piFinset (fun _ : Fin J => S)).filter
        (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card)).card ≤
      (J * J - J) * (Bad.card ^ 2 * S.card ^ (J - 2)) := by
  rw [← bad_runs_second_moment J S Bad hB, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  calc ∑ f ∈ (Fintype.piFinset (fun _ : Fin J => S)).filter
          (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card), m * (m - 1)
      ≤ ∑ f ∈ (Fintype.piFinset (fun _ : Fin J => S)).filter
          (fun f => m ≤ (Finset.univ.filter (fun j => f j ∈ Bad)).card),
          (Finset.univ.filter (fun j => f j ∈ Bad)).card *
            ((Finset.univ.filter (fun j => f j ∈ Bad)).card - 1) := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        have h := (Finset.mem_filter.mp hf).2
        exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)
