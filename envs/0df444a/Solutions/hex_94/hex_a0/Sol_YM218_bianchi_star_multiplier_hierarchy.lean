-- Prove2me | solution 1 for YM218.bianchi_star_multiplier_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:50:21.96393+00:00
-- url     : https://prove2.me/submissions/e4bc9431-00dd-4fdd-aaf1-c616550ce2ef

theorem solution :
    (5 + 4) * 7 = 63 ∧
    (3 + 3) * 35 = 210 ∧
    (7 + 7 + 3) * 5 = 85 ∧
    63 < 70 ∧ 70 < 85 ∧
    85 * 1000 > 63 * 1349 := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
