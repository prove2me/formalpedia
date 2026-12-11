-- Prove2me | solution 2 for QuantumCRNT.T36_ring_speedup_threshold_certificate
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:42:48.450574+00:00
-- url     : https://prove2.me/submissions/627123fb-dfa8-43e9-b510-60321122cc90

theorem solution :
    -- 16/35 * (135/100)^2 = 16 * 18225 / (35 * 10000) = 291600 / 350000 < 1!
    (16 * 135 * 135 : Int) < 35 * 100 * 100 := by omega
