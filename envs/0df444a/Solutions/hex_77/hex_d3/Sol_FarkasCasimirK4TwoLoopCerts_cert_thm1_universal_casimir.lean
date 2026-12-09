-- Prove2me | solution 1 for FarkasCasimirK4TwoLoopCerts.cert_thm1_universal_casimir
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:19:17.758823+00:00
-- url     : https://prove2.me/submissions/c2794388-2b1f-44db-9634-e3e77f09a270

theorem solution :
    (5 * 5 - 2 * 5 - 4 = 11) ∧
    (5 * 5 + 2 * 5 - 4 = 31) ∧
    (6 * 6 - 2 * 6 - 4 = 20) ∧
    (20 + 27 + 20 = 67) ∧
    (67 - 2 = 5 * 13) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩
