-- Prove2me | solution 1 for OV82.binom_adj_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:41:01.073119+00:00
-- url     : https://prove2.me/submissions/158a0ae0-fe24-4076-be7b-25bb4a08304a

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_d0.hex_10.Thm_OV82_binom_gt_zero
import Theorems.hex_62.hex_e4.Thm_OV82_binom_one

open OV82

theorem solution (n k : Nat) (h : k ≤ n) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; rfl
  | succ n ih =>
    cases k with
    | zero =>
      rw [binom_one (n + 1)]
      have h0 : binom (n + 1) 0 = 1 := rfl
      rw [h0]; omega
    | succ k' =>
      have hle : k' ≤ n := by omega
      by_cases hkn : k' = n
      · have hgt : binom (n + 1) (k' + 2) = 0 := binom_gt_zero (n + 1) (k' + 2) (by omega)
        have hzero : n + 1 - (k' + 1) = 0 := by omega
        rw [hgt, hzero]; simp
      · have hlt : k' + 1 ≤ n := by omega
        have hp : binom (n + 1) (k' + 2) = binom n (k' + 1) + binom n (k' + 2) := rfl
        rw [hp, Nat.mul_add]
        have h1 := ih k' hle
        have h2 := ih (k' + 1) hlt
        have hs : (k' + 2) * binom n (k' + 1) =
            (k' + 1) * binom n (k' + 1) + binom n (k' + 1) := by
          have hk2 : k' + 2 = (k' + 1) + 1 := rfl
          rw [hk2, Nat.add_mul, Nat.one_mul]
        rw [hs, h1, h2]
        have hp2 : binom (n + 1) (k' + 1) = binom n k' + binom n (k' + 1) := rfl
        rw [hp2]
        have hsub1 : n + 1 - (k' + 1) = n - k' := by omega
        have hsub2 : n - k' = (n - (k' + 1)) + 1 := by omega
        rw [hsub1, Nat.mul_add]
        have hstep : (n - k') * binom n (k' + 1) =
            (n - (k' + 1)) * binom n (k' + 1) + binom n (k' + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        rw [hstep]
        omega
