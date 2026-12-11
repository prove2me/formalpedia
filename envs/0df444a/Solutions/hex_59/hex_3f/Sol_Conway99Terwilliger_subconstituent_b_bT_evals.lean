-- Prove2me | solution 1 for Conway99Terwilliger.subconstituent_b_bT_evals
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:18:21.713617+00:00
-- url     : https://prove2.me/submissions/c2316c5d-0d43-49be-b132-e0681aafcafd

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem solution :
    (11 - 1 + 14 : Nat) = 24 ∧ (11 - 1 : Nat) = 10 ∧ (11 + 1 : Nat) = 12 := by decide
