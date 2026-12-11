-- Prove2me | solution 1 for BkmEntropicCurvature.thm24_global_I_positivity_equator_and_pole
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:23:07.918594+00:00
-- url     : https://prove2.me/submissions/8567ddcc-41b2-42f0-a326-d35ebcd97ab5

theorem solution :
    -- At r = 3/5, ar = 69/100..70/100: r*ar > 0 AND r - (1-r)*ar >= 3/5 - (2/5)*(7/10) = 16/50 > 0!
    (3 * 69 > (0 : Int)) /\ (3 * 10 - 2 * 7 = (16 : Int)) /\ ((16 : Int) > 0) := by
  decide
