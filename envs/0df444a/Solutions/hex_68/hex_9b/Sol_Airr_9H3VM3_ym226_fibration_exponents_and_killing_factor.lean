-- Prove2me | solution 1 for Airr_9H3VM3.ym226_fibration_exponents_and_killing_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:00:15.263642+00:00
-- url     : https://prove2.me/submissions/63ef2901-bccb-4e1c-8fdd-4e54a82b23ac

theorem solution :
    ((2 - 1) * (2 + 2) = 2 * 2) ∧
    ((3 - 1) * (3 + 2) = 2 * 5) ∧
    ((4 - 1) * (4 + 2) = 2 * 9) ∧
    ((6 - 1) * (6 + 2) = 2 * 20) ∧
    (3580 < 4000) :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl⟩
