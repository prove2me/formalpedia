-- Prove2me | solution 1 for QuantumCRNT.T26_ring_classical_deficiency_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:40:11.70312+00:00
-- url     : https://prove2.me/submissions/cf30b29f-efea-42cf-936a-d58471017bca

theorem solution (L : Int) :
    L - 1 - (L - 1) = 0 := by omega
