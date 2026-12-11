-- Prove2me | solution 1 for YM183.b16_multistar_anchor_partition_conservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:43:58.72915+00:00
-- url     : https://prove2.me/submissions/0ce375cc-c109-4458-8de2-f20758990363

theorem solution :
    (48 + 48 + 128 = 224) ∧
    (2 * 48 + 2 * 48 + 48 + 48 = 288) ∧
    (48 = 16 * 3 ∧ 128 = 16 * 8) ∧
    (3 * 3 + 3 * 2 + 3 * 2 = 21) ∧
    (112 - 29 = 83 ∧ 83 - 21 = 62) := by
  refine ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide, ⟨by decide, by decide⟩⟩
