-- Prove2me | solution 1 for YM186.wv16_multistar_anchor_partition_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:10:16.705576+00:00
-- url     : https://prove2.me/submissions/c3ab2ecb-462f-4383-b7f4-8138b66c4493

theorem solution :
    (64 * 3 + 96 * 2 + 64 * 1 = 448) ∧
    (32 * 14 = 448) ∧
    (64 = 8 * 8) ∧
    (64 = 16 * 4) ∧
    (96 = 16 * 6) ∧
    (4 * 3 + 6 * 2 + 4 * 1 = 28) ∧
    (4 * 7 = 28) ∧
    (7 + 42 = 49) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
