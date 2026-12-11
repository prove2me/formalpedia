-- Prove2me | solution 2 for BinaryTrinomials.pow4_add6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:11:40.154644+00:00
-- url     : https://prove2.me/submissions/14d85b0d-42d6-43ea-8d6b-22d1ac471f4d

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_9d.hex_f5.Thm_BinaryTrinomials_pow4_add3

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 6) = 4096 * pow4 k := by
  have h1 : k + 6 = (k + 3) + 3 := by omega
  rw [h1, pow4_add3, pow4_add3]
  omega
