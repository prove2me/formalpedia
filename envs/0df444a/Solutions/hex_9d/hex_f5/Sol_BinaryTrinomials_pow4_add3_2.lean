-- Prove2me | solution 2 for BinaryTrinomials.pow4_add3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:10:49.759812+00:00
-- url     : https://prove2.me/submissions/e68787d0-0124-4d1a-b3bb-bbef55a7e020

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_ce.hex_3f.Thm_BinaryTrinomials_pow4_succ

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 3) = 64 * pow4 k := by
  rw [pow4_succ, pow4_succ, pow4_succ]
  omega
