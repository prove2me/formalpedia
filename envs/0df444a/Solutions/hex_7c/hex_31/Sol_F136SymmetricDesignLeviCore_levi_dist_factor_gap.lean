-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_dist_factor_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:16:09.76788+00:00
-- url     : https://prove2.me/submissions/0afa79a0-69f1-40c2-be80-c3a59fca2f7c

theorem solution (v k : Int) :
    (5 * v - 2 * k - 2) - (v - 2 * k + 2) = 4 * (v - 1) := by omega
