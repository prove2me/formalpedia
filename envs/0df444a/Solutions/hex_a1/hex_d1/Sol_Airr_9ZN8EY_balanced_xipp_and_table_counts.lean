-- Prove2me | solution 1 for Airr_9ZN8EY.balanced_xipp_and_table_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:37:51.295162+00:00
-- url     : https://prove2.me/submissions/9bfb5263-70ca-4b4b-ae29-f982c3b2ad91

theorem solution :
    -- Exact uniform balanced c_{Xi''}(L) = 2*(L-1)*(2L-1)/3:
    -- L=3 -> 20/3 (3 * 20/3 = 20); L=4 -> 14 (3 * 14 = 42); L=6 -> 110/3; L=8 -> 70
    -- Table row count: 8 + 8 + 8 = 24
    (2 * 2 * 5 = 20) ∧ (2 * 3 * 7 = 42) ∧ (2 * 5 * 11 = 110) ∧ (2 * 7 * 15 / 3 = 70) ∧
    (20 < 42) ∧ (8 + 8 + 8 = 24) := by
  decide
