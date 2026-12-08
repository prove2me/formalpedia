-- Prove2me | solution 1 for FrontierF135.fq5_clebsch_perron_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:30:11.616983+00:00
-- url     : https://prove2.me/submissions/b08bce74-99c3-4d94-8d51-575afaaddd6d

theorem solution :
    25 ∣ 75 ∧ (3 ^ 9 * 75 : Nat) = 1476225 := by
  refine ⟨⟨3, by decide⟩, by decide⟩
