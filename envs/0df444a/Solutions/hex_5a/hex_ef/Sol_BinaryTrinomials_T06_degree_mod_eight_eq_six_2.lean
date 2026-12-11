-- Prove2me | solution 2 for BinaryTrinomials.T06_degree_mod_eight_eq_six
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:09:47.629878+00:00
-- url     : https://prove2.me/submissions/3fcd28dc-584f-45ba-a93b-098fd71fef18

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_46.hex_3f.Thm_BinaryTrinomials_T01_degree_divisibility_exact
import Theorems.hex_6b.hex_2f.Thm_BinaryTrinomials_pow4_add2

open BinaryTrinomials

theorem solution (k : Nat) (hk : 2 ≤ k) : m_deg k % 8 = 6 := by
  cases k with
  | zero => omega
  | succ k1 =>
    cases k1 with
    | zero => omega
    | succ j =>
      have hdiv := T01_degree_divisibility_exact (j + 1 + 1)
      have h16 : pow4 (j + 1 + 1) = 16 * pow4 j := pow4_add2 j
      omega
