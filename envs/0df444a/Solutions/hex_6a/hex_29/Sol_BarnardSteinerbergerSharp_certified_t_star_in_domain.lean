-- Prove2me | solution 1 for BarnardSteinerbergerSharp.certified_t_star_in_domain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:53:20.494413+00:00
-- url     : https://prove2.me/submissions/9a172078-c1f5-48b5-a5b4-f135216a5a27

theorem solution :
    (0 : Int) < 1785393877 ∧ (1785393878 : Int) * 1785393878 * 2 < 10000000000 * 10000000000 := by decide
