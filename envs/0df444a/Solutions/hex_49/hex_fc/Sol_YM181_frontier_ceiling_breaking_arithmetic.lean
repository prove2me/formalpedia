-- Prove2me | solution 1 for YM181.frontier_ceiling_breaking_arithmetic
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:18:10.71114+00:00
-- url     : https://prove2.me/submissions/fddd9376-a5a1-41d8-a650-0643a6d278ee

theorem solution :
    (29501 < 30920) ∧
    (30983 < 31470) ∧
    (37700 < 12 * 3147) ∧
    (37100 < 12 * 3092) := by
  refine ⟨by decide, by decide, by decide, by decide⟩
