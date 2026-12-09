-- Prove2me | solution 1 for F141CayleySymAltSNF.st4_tr4_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:21:18.957282+00:00
-- url     : https://prove2.me/submissions/04171081-3aec-4133-b0ef-5cceb9ed92ac

theorem solution :
    (17 + 3 + 1 + 1 + 1 + 1 : Int) = 24 ∧
    (2 + 16 + 4 + 1 + 1 : Int) = 24 ∧
    (10 + 4 + 5 + 1 + 2 + 1 + 1 : Int) = 24 ∧
    (2 + 13 + 7 + 1 + 1 : Int) = 24 := by decide
