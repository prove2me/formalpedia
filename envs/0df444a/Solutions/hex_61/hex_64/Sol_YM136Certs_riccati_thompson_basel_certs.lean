-- Prove2me | solution 1 for YM136Certs.riccati_thompson_basel_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:24:18.009767+00:00
-- url     : https://prove2.me/submissions/a1924d31-1e60-4a2c-9304-3a87a245595f

theorem solution :
    (5 * 5 == 3 * 3 + 16) = true ∧
    Nat.blt (1 * 25) (16 * 4) = true ∧
    Nat.blt (4 * 9) (25 * 3) = true ∧
    Nat.blt (2 * 12) 25 = true ∧
    (4 * 11 * 15 == 3 * 10 * 22) = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
