-- Prove2me | solution 1 for QuantumEntanglementCatalysis.correlated_catalysis_exact_saturation_4x2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:33:48.85415+00:00
-- url     : https://prove2.me/submissions/f167d8a7-ad59-4bb2-95d2-723ea9158cb0

theorem solution :
    -- Scale by 120: p x u_2 = (30, 30, 10, 10, 10, 10, 10, 10)
    -- P_SC sorted = (30, 30, 24, 24, 6, 6, 0, 0)
    -- q x u_2 = [[27, 27], [27, 27], [6, 6], [0, 0]]
    -- Marginals: row sums (54, 54, 12, 0), col sums (60, 60)
    (30 + 24 = 54) ∧ (24 + 30 = 54) ∧ (6 + 6 = 12) ∧
    (30 + 24 + 6 + 0 = 60) ∧ (24 + 30 + 6 + 0 = 60) ∧
    -- Majorization p x u_2 <= P_SC:
    (30 ≤ 30) ∧ (60 ≤ 60) ∧ (70 ≤ 84) ∧ (80 ≤ 108) ∧ (90 ≤ 114) ∧ (100 ≤ 120) ∧ (110 ≤ 120) ∧
    -- Exact L^1 norm: |30-27| + |24-27| + |24-27| + |30-27| = 12 = 2 * (60 - 54) = 4 * (60 - 54) / 2
    (3 + 3 + 3 + 3 = 12) ∧ (12 = 2 * (60 - 54)) := by
  omega
