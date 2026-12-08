-- Prove2me | solution 1 for VextCinCvKstringCerts.kstring_strong_coupling_coeffs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:35:01.474876+00:00
-- url     : https://prove2.me/submissions/ac087565-a427-4d99-862c-f15a977d40a0

theorem solution :
    (4 * 36 = 144) ∧
    (6 * 64 = 384) ∧
    (4 * 25 = 100) ∧
    (6 * 100 = 600) ∧
    (2 * 10 * 100 = 2000) ∧
    (9 * 400 = 3600) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
