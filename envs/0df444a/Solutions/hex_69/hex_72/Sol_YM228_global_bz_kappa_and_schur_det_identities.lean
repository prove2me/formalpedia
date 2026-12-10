-- Prove2me | solution 1 for YM228.global_bz_kappa_and_schur_det_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:21:25.10491+00:00
-- url     : https://prove2.me/submissions/fc00b4a1-f3bf-4832-a182-7240508f9055

theorem solution :
    (16 / 2 : Nat) = 8 ∧
    (8 * 3 = 3 * 8) ∧
    (4 ^ 4 * 8 ^ 6 * 12 ^ 4 * 16 : Nat) = 2 ^ 38 * 3 ^ 4 ∧
    (4 ^ 12 * 2 ^ 6 * 16 ^ 3 * 2 : Nat) = 2 ^ 43 := by
  refine ⟨rfl, rfl, rfl, rfl⟩
