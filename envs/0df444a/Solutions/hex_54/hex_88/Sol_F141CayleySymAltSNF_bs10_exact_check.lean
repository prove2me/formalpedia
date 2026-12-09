-- Prove2me | solution 1 for F141CayleySymAltSNF.bs10_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:20:45.372658+00:00
-- url     : https://prove2.me/submissions/fa2985ef-4273-4085-b17d-112eaecf5684

theorem solution :
    (10 * (10 - 1) : Int) / 2 = 45 ∧
    (2 + 43 + 1 : Int) = 46 ∧
    (10 * 9 : Int) = 90 := by decide
