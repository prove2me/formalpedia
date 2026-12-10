-- Prove2me | solution 1 for YM228.combes_thomas_exact_brackets
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:22:44.002292+00:00
-- url     : https://prove2.me/submissions/b9d7a84f-5d71-44f2-8a99-a98d139fe478

theorem solution :
    (2 * 88137 < 2 * 93863) ∧
    (93863 * 100 > 88137 * 106) ∧
    (14142 * 14142 < 2 * 10000 * 10000) ∧
    (2 * 10000 * 10000 < 14143 * 14143) := by
  refine ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
