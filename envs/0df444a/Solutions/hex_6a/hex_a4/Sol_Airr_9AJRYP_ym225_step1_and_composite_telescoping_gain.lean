-- Prove2me | solution 1 for Airr_9AJRYP.ym225_step1_and_composite_telescoping_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:20:36.41211+00:00
-- url     : https://prove2.me/submissions/20f25cd8-030c-47c8-83d4-edc74795dd27

theorem solution :
    (3 * 0 + 36 * 2 + 105 * 4 + 66 * 6 + 6 * 8 = 936) ∧
    (936 = 13 * 72) ∧
    (6 * 0 + 48 * 2 + 108 * 4 + 48 * 6 + 6 * 8 = 864) ∧
    (864 = 4 * 216) ∧
    (16 * 9 < 169) ∧
    (16 * 9 * 1000 < 169 * 853) := by
  refine ⟨rfl, rfl, rfl, rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
