-- Prove2me | solution 1 for Airr_8CA8N6.ym231_hofstadter_exact_algebraic_edges
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:53:46.806774+00:00
-- url     : https://prove2.me/submissions/e5dc1b91-3d47-4e2d-9740-bdfa7ef32f5f

theorem solution :
    -- Z^4 M = 6 (B = 2*pi/3): lam_FP = 3 - sqrt(3) in (1.26794, 1.26795)
    -- <=> (3 - 1.26794)^2 > 3 and (3 - 1.26795)^2 < 3
    ((300000 - 126794) * (300000 - 126794) > 3 * 100000 * 100000) ∧
    ((300000 - 126795) * (300000 - 126795) < 3 * 100000 * 100000) ∧
    -- Z^4 M = 8 (B = pi/2): lam_FP = 4 - 2*sqrt(2) in (1.17157, 1.17158)
    -- <=> (4 - 1.17157)^2 > 8 and (4 - 1.17158)^2 < 8
    ((400000 - 117157) * (400000 - 117157) > 8 * 100000 * 100000) ∧
    ((400000 - 117158) * (400000 - 117158) < 8 * 100000 * 100000) := by
  decide
