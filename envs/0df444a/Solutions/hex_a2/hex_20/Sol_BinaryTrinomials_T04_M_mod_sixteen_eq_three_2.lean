-- Prove2me | solution 2 for BinaryTrinomials.T04_M_mod_sixteen_eq_three
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:09:14.023894+00:00
-- url     : https://prove2.me/submissions/e40246a8-e8db-4392-8c45-dd2c29fba628

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_6b.hex_2f.Thm_BinaryTrinomials_pow4_add2

open BinaryTrinomials

theorem solution (k : Nat) (hk : 2 ≤ k) : M_mod k % 16 = 3 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ j =>
      unfold M_mod
      rw [pow4_add2 j]
      omega
