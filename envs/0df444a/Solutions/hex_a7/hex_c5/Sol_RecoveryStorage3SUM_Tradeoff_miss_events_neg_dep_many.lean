-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.miss_events_neg_dep_many
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:50:17.719111+00:00
-- url     : https://prove2.me/submissions/45768c4d-0b15-4a87-a3ee-5fb164d139d5

import Theorems.hex_81.hex_25.Thm_RecoveryStorage3SUM_Tradeoff_miss_events_neg_dep

set_option autoImplicit false

open RecoveryStorage3SUM.Tradeoff in
theorem solution (N m : ℕ) (w : ℕ → ℕ) (k : ℕ) (hN : ∑ i ∈ Finset.range k, w i ≤ N) :
    (N - ∑ i ∈ Finset.range k, w i).choose m * N.choose m ^ k ≤
      N.choose m * ∏ i ∈ Finset.range k, (N - w i).choose m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ] at hN ⊢
    rw [Finset.prod_range_succ]
    have ih' := ih (by omega)
    have h2 := miss_events_neg_dep N (∑ i ∈ Finset.range k, w i) (w k) m hN
    rw [show N - (∑ i ∈ Finset.range k, w i + w k) = N - ∑ i ∈ Finset.range k, w i - w k by omega]
    calc (N - ∑ i ∈ Finset.range k, w i - w k).choose m * N.choose m ^ (k + 1)
        = ((N - ∑ i ∈ Finset.range k, w i - w k).choose m * N.choose m) * N.choose m ^ k := by
          ring
      _ ≤ ((N - ∑ i ∈ Finset.range k, w i).choose m * (N - w k).choose m) * N.choose m ^ k :=
          Nat.mul_le_mul_right _ h2
      _ = ((N - ∑ i ∈ Finset.range k, w i).choose m * N.choose m ^ k) * (N - w k).choose m := by
          ring
      _ ≤ (N.choose m * ∏ i ∈ Finset.range k, (N - w i).choose m) * (N - w k).choose m :=
          Nat.mul_le_mul_right _ ih'
      _ = N.choose m * ((∏ i ∈ Finset.range k, (N - w i).choose m) * (N - w k).choose m) := by
          ring
