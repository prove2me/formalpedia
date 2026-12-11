-- Prove2me | solution 1 for Conway99Terwilliger.srg99_pentagon_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:21:47.640758+00:00
-- url     : https://prove2.me/submissions/8ebf17bb-9c1f-4bc3-b78b-c6a0769f8f27

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    let tr5 : Nat := 14^5 + 54 * 3^5 - 44 * 4^5
    let w3 : Nat := 30 * 231
    let w4 : Nat := 30 * 231 * 12
    tr5 = 505890 ∧
    (tr5 - w3 - w4) / 10 = 41580 ∧
    (tr5 - w3 - w4) % 10 = 0 ∧
    693 * 12 = 8316 ∧
    41580 - 8316 = 33264 := by decide
