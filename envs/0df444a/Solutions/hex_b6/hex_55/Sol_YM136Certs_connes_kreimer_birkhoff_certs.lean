-- Prove2me | solution 1 for YM136Certs.connes_kreimer_birkhoff_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:25:39.232515+00:00
-- url     : https://prove2.me/submissions/7300e2f1-771f-4de7-8435-3127d53f11bd

theorem solution :
    (1 + 1 + 2 + 4 + 9 == 17) = true ∧
    (4 * 12 == 3 * 12 + 12) = true ∧
    (6 + 3 == 8 + 1) = true ∧
    (2 * 1 == 2) = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩
