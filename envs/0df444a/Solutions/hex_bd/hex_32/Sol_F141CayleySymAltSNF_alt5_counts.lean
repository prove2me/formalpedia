-- Prove2me | solution 1 for F141CayleySymAltSNF.alt5_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:22:25.368977+00:00
-- url     : https://prove2.me/submissions/41c2d80e-120b-446a-8916-2aa65b4d49fa

theorem solution :
    (40 + 5 + 7 + 8 : Int) = 60 ∧
    (40 + 5 + 1 + 1 + 7 + 1 + 4 + 1 : Int) = 60 ∧
    (40 + 5 + 1 + 8 + 6 : Int) = 60 ∧
    (27 + 21 + 4 + 3 + 1 + 4 : Int) = 60 := by decide
