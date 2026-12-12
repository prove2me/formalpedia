-- Prove2me | solution 1 for OV82.binom_vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:42:03.057317+00:00
-- url     : https://prove2.me/submissions/3908957a-4593-41e8-bd9f-e30d6308a211

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_5f.hex_8a.Thm_OV82_sumRangeNat_add
import Theorems.hex_8f.hex_1d.Thm_OV82_sumRangeNat_congr
import Theorems.hex_a0.hex_52.Thm_OV82_sumRangeNat_succ_shift
import Theorems.hex_f0.hex_4e.Thm_OV82_sumRangeNat_zero

open OV82

theorem solution (n m k : Nat) :
    binom (n + m) k = sumRangeNat (fun j => binom n j * binom m (k - j)) k := by
  induction n generalizing k with
  | zero =>
    rw [Nat.zero_add]
    cases k with
    | zero => simp [sumRangeNat, binom]
    | succ k' =>
      rw [sumRangeNat_succ_shift]
      have h0 : binom 0 0 * binom m (k' + 1 - 0) = binom m (k' + 1) := by
        simp [binom]
      have hrest : sumRangeNat (fun j => binom 0 (j + 1) * binom m (k' + 1 - (j + 1))) k' = 0 := by
        rw [sumRangeNat_congr _ (fun _ => 0) k' (fun j _ => by simp [binom]), sumRangeNat_zero]
      rw [h0, hrest]; omega
  | succ n ih =>
    cases k with
    | zero =>
      simp [sumRangeNat, binom]
    | succ k' =>
      have hp : binom (n + 1 + m) (k' + 1) = binom (n + m) k' + binom (n + m) (k' + 1) := by
        have hnm : n + 1 + m = (n + m) + 1 := by omega
        rw [hnm]; rfl
      rw [hp, ih k', ih (k' + 1)]
      rw [sumRangeNat_succ_shift (fun j => binom (n + 1) j * binom m (k' + 1 - j)) k']
      rw [sumRangeNat_succ_shift (fun j => binom n j * binom m (k' + 1 - j)) k']
      have h0 : binom (n + 1) 0 * binom m (k' + 1 - 0) = binom n 0 * binom m (k' + 1 - 0) := by
        simp [binom]
      rw [h0]
      have hsplit : sumRangeNat (fun j => binom (n + 1) (j + 1) * binom m (k' + 1 - (j + 1))) k' =
          sumRangeNat (fun j => binom n j * binom m (k' - j)) k' +
          sumRangeNat (fun j => binom n (j + 1) * binom m (k' + 1 - (j + 1))) k' := by
        rw [← sumRangeNat_add]
        apply sumRangeNat_congr
        intro j hj
        have hsub : k' + 1 - (j + 1) = k' - j := by omega
        rw [hsub]
        change (binom n j + binom n (j + 1)) * binom m (k' - j) =
          binom n j * binom m (k' - j) + binom n (j + 1) * binom m (k' - j)
        exact Nat.add_mul _ _ _
      rw [hsplit]
      omega
