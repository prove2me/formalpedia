-- Prove2me | solution 2 for FiniteFreeAnticommutator.proj_U4_P2_P2_edge_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:43:04.015792+00:00
-- url     : https://prove2.me/submissions/b49de3e4-9d2a-44b5-8e91-ded8ab93f940

theorem solution :
    let val : Int := 60 * 1 - 120 * (-4) + 24 * 16 + 16 * (-64) + 256
    val = 156 ∧ 0 < val := by
  decide
