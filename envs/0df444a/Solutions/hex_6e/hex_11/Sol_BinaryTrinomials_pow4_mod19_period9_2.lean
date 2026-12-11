-- Prove2me | solution 2 for BinaryTrinomials.pow4_mod19_period9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:12:30.941471+00:00
-- url     : https://prove2.me/submissions/8a875bd0-fe75-42ca-82a5-9900dffaa668

import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY
import Theorems.hex_9d.hex_f5.Thm_BinaryTrinomials_pow4_add3
import Theorems.hex_60.hex_da.Thm_BinaryTrinomials_pow4_add6

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 9) % 19 = pow4 k % 19 := by
  have h1 : k + 9 = (k + 6) + 3 := by omega
  rw [h1, pow4_add3, pow4_add6]
  omega
