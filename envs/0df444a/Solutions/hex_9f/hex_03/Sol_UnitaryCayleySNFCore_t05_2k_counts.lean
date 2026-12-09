-- Prove2me | solution 1 for UnitaryCayleySNFCore.t05_2k_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:58:15.145667+00:00
-- url     : https://prove2.me/submissions/c25c17e0-4225-4529-ad94-c5f8f8699955

theorem solution :
    2 + 1 + 1 = 4 ∧
    2 + 4 + 1 + 1 = 8 ∧ 2 * 10 = 20 ∧
    2 + 12 + 1 + 1 = 16 ∧ 6 * 22 = 132 ∧
    2 + 28 + 1 + 1 = 32 ∧ 14 * 46 = 644 := by decide
