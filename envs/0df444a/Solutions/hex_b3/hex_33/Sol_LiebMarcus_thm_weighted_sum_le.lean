-- Prove2me | solution 1 for LiebMarcus.thm_weighted_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:41:49.286978+00:00
-- url     : https://prove2.me/submissions/cc06025e-349e-4820-8f8f-a84621765953

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX
import Theorems.hex_ae.hex_4a.Thm_LiebMarcus_sumRange_succ

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (q M : Nat) (w t : Nat → Nat)
    (hw : ∀ k, k < q → w k ≤ M) :
    sumRange (fun k => w k * t k) q ≤ M * sumRange t q := by
  induction q with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, Nat.mul_add]
    exact Nat.add_le_add
      (ih (fun k hk => hw k (Nat.lt_succ_of_lt hk)))
      (Nat.mul_le_mul_right (t m) (hw m (Nat.lt_succ_self m)))
