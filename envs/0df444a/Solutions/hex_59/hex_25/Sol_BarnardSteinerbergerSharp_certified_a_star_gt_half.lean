-- Prove2me | solution 1 for BarnardSteinerbergerSharp.certified_a_star_gt_half
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:53:03.78333+00:00
-- url     : https://prove2.me/submissions/4c438a7b-afd6-491c-856d-4417201efd91

theorem solution :
    (1 : Int) * 10000 < 2 * 5471 ∧ (5472 : Int) * 4 < 3 * 10000 := by decide
