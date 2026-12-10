-- Prove2me | solution 1 for BinaryTrinomials.pow4_add2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:12:43.12278+00:00
-- url     : https://prove2.me/submissions/3cce3290-0ef0-4a86-94a9-cd06aa1647f1

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_ce.hex_3f.Thm_BinaryTrinomials_pow4_succ

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 2) = 16 * pow4 k := by
  rw [pow4_succ, pow4_succ]
  omega
