-- Prove2me | solution 1 for Conway99Terwilliger.order11_row_profile_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:24:02.03071+00:00
-- url     : https://prove2.me/submissions/ce271530-a38b-4832-adb8-f3b8120a4f07

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW
import Mathlib.Tactic

open Conway99Terwilliger

theorem solution :
    (34 : Int) - 6 - 36 < 0 ∧
    (34 - 4 - 16 : Nat) = 14 ∧
    (34 - 2 - 4 : Nat) = 28 ∧
    (34 - 0 - 0 : Nat) = 34 := by norm_num
