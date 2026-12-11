-- Prove2me | solution 2 for BinaryTrinomials.pow4_mod13_period6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:11:56.806047+00:00
-- url     : https://prove2.me/submissions/430a005b-0ff8-425b-8e77-1a6d1170d44f

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_60.hex_da.Thm_BinaryTrinomials_pow4_add6

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 6) % 13 = pow4 k % 13 := by
  rw [pow4_add6 k]
  omega
