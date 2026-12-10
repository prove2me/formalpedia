-- Prove2me | solution 1 for YM182.b16_multistar_anchor_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:29:44.490508+00:00
-- url     : https://prove2.me/submissions/93815eb9-18be-4e49-9c0d-cd3dc1fa2b4f

theorem solution :
    (3 * 1 + 3 * 0 + 3 * 1 + 8 = 14) ∧
    (3 * 2 + 3 * 2 + 3 * 1 + 3 = 18) ∧
    (3 + 3 + 3 = 9) ∧
    (14 + 18 = 32) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
