-- Prove2me | solution 2 for YM183.wilson_d4_su2_milestone_ordering
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:44:43.892766+00:00
-- url     : https://prove2.me/submissions/07be75bb-8e90-4e74-a07a-843320732c17

theorem solution :
    (9 * 31416 < 128 * 22090) ∧
    (22090 * 1177 < 26000 * 1000) ∧
    (26000 < 29501) ∧
    (29501 < 30983) ∧
    (30983 < 31470) ∧
    (31470 < 31670) ∧
    (31670 < 33490) ∧
    (31670 * 10000 > 9456 * 33490) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
