-- Prove2me | solution 1 for FrontierF134.kneser_top_div_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:25:14.996948+00:00
-- url     : https://prove2.me/submissions/03c7ae39-7030-47df-a910-d6d443ae912b

theorem solution :
    22 ∣ 66 ∧ 30 ∣ 90 ∧ 39 ∣ 117 := by
  refine ⟨⟨3, by decide⟩, ⟨3, by decide⟩, ⟨3, by decide⟩⟩
