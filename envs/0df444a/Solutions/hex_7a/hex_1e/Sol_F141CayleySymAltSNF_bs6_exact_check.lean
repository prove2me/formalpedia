-- Prove2me | solution 1 for F141CayleySymAltSNF.bs6_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:20:33.929439+00:00
-- url     : https://prove2.me/submissions/dd52f5d2-d015-47dc-9510-d2b39f8c8693

theorem solution :
    (6 * (6 - 1) : Int) / 2 = 15 ∧
    (2 + 13 + 1 + 704 : Int) = 720 ∧
    (6 * 5 : Int) = 30 := by decide
