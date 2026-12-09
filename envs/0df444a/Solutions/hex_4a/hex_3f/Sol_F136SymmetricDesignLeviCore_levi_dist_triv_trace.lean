-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_dist_triv_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:15:53.057682+00:00
-- url     : https://prove2.me/submissions/3940cbf3-0cfd-4290-b915-6ed7337211aa

theorem solution (v : Int) :
    2 * (v - 1) + 2 * (v - 1) = 4 * (v - 1) := by omega
