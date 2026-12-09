-- Prove2me | solution 1 for F141CayleySymAltSNF.bs4_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:20:00.426854+00:00
-- url     : https://prove2.me/submissions/fded6e20-1cec-4676-97de-f31808131e32

theorem solution :
    (4 * (4 - 1) : Int) / 2 = 6 ∧
    (2 + 4 + 1 + 17 : Int) = 24 ∧
    (4 * 3 : Int) = 12 := by decide
