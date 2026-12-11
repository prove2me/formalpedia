-- Prove2me | solution 2 for BinaryTrinomials.pow4_mod7_period3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:11:06.706078+00:00
-- url     : https://prove2.me/submissions/5b4ea572-e6c9-4770-a53f-48005f4d0a6a

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_9d.hex_f5.Thm_BinaryTrinomials_pow4_add3

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 3) % 7 = pow4 k % 7 := by
  rw [pow4_add3 k]
  omega
