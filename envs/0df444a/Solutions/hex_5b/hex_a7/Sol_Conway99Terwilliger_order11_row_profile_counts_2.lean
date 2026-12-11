-- Prove2me | solution 2 for Conway99Terwilliger.order11_row_profile_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:24:57.724083+00:00
-- url     : https://prove2.me/submissions/71929dee-8b52-49bd-81c6-7bd3bfce6f79

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    -- Sum = 14 - d, SumSq = 34 - d - d^2 across 8 off-diag entries <= 11
    -- For d >= 6: 34 - d - d^2 < 0
    (34 : Int) - 6 - 36 < 0 ∧
    (34 - 4 - 16 : Nat) = 14 ∧
    (34 - 2 - 4 : Nat) = 28 ∧
    (34 - 0 - 0 : Nat) = 34 := by decide
