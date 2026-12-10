-- Prove2me | solution 1 for QuantumImmunology.T26_mub_zero_dephasing_eradication
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:30:32.45987+00:00
-- url     : https://prove2.me/submissions/7506fdf7-aebe-4e4c-ae80-c27f22c55b14

theorem solution (alpha : Int) (_ha : 0 < alpha) :
    (alpha + alpha) = 2 * alpha := by omega
