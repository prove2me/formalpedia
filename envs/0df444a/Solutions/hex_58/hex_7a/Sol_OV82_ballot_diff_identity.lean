-- Prove2me | solution 1 for OV82.ballot_diff_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:43:21.140707+00:00
-- url     : https://prove2.me/submissions/4a75c19f-7b44-4920-b249-bfaf81b8c1c2

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_a4.hex_01.Thm_OV82_succ_mul_binom_succ

open OV82

theorem solution (m k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    (2 * m + 1 - 2 * k) * binom (2 * m + 1) k + (2 * m + 1) * binom (2 * m) (k - 1) =
      (2 * m + 1) * binom (2 * m) k := by
  cases k with
  | zero => omega
  | succ k' =>
    have habs := succ_mul_binom_succ (2 * m) k'
    have hpas : binom (2 * m + 1) (k' + 1) = binom (2 * m) k' + binom (2 * m) (k' + 1) := rfl
    have hsub : k' + 1 - 1 = k' := by omega
    rw [hsub]
    have hsplit : (2 * m + 1 - 2 * (k' + 1)) * binom (2 * m + 1) (k' + 1) +
        2 * (k' + 1) * binom (2 * m + 1) (k' + 1) =
        (2 * m + 1) * binom (2 * m + 1) (k' + 1) := by
      rw [← Nat.add_mul]
      have : 2 * m + 1 - 2 * (k' + 1) + 2 * (k' + 1) = 2 * m + 1 := by omega
      rw [this]
    have h2k : 2 * (k' + 1) * binom (2 * m + 1) (k' + 1) =
        2 * ((2 * m + 1) * binom (2 * m) k') := by
      rw [Nat.mul_assoc 2 (k' + 1), habs]
    have hp2 : (2 * m + 1) * binom (2 * m + 1) (k' + 1) =
        (2 * m + 1) * binom (2 * m) k' + (2 * m + 1) * binom (2 * m) (k' + 1) := by
      rw [hpas, Nat.mul_add]
    rw [h2k, hp2] at hsplit
    omega
