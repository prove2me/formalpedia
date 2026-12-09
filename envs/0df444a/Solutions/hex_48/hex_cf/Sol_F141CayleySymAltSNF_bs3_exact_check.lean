-- Prove2me | solution 1 for F141CayleySymAltSNF.bs3_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:19:49.028815+00:00
-- url     : https://prove2.me/submissions/0591e13c-9dcb-494a-9fc9-ecd435714602

theorem solution :
    (3 * (3 - 1) : Int) / 2 = 3 ∧
    (3 + 1 + 2 : Int) = 6 ∧
    (3 * 2 : Int) = 6 := by decide
