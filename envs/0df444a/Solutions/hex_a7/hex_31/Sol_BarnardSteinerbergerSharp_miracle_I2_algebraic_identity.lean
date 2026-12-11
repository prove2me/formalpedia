-- Prove2me | solution 1 for BarnardSteinerbergerSharp.miracle_I2_algebraic_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:49:02.326319+00:00
-- url     : https://prove2.me/submissions/d090e74c-e58c-41eb-b6ee-1e391e564436

theorem solution (t : Int) :
    (1 + t * t) + t * t = 1 + 2 * (t * t) := by omega
