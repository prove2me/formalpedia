-- Prove2me | solution 1 for VextCinCvKstringCerts.bernoulli_quartic_and_cv_signs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:34:33.17668+00:00
-- url     : https://prove2.me/submissions/e6b4e0cb-491b-4884-a1c6-a427ee78371f

theorem solution :
    (1 + 2 = 3) ∧
    (8 * 6 = 48) ∧
    (4 * (16 + 1) - 4 * 16 = 4) ∧
    (5 * (25 + 1) - 5 * 20 = 30) ∧
    (6 * (36 + 1) - 6 * 24 = 78) ∧
    (2 * 12 = 24) ∧
    (Nat.blt 0 4 = true) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
