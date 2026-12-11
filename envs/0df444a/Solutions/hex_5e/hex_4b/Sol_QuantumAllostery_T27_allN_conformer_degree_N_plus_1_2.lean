-- Prove2me | solution 2 for QuantumAllostery.T27_allN_conformer_degree_N_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:19:51.234765+00:00
-- url     : https://prove2.me/submissions/537b46d4-5692-4dc5-958e-325b1ab8f35a

theorem solution (N : Int) (_hN : 1 ≤ N) :
    N < N + 1 := by omega
