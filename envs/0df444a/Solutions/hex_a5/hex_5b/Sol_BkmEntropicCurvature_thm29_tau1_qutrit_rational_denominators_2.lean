-- Prove2me | solution 2 for BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:24:21.055851+00:00
-- url     : https://prove2.me/submissions/43adea69-1939-4837-b101-60b3fbeb303d

theorem solution :
    (1 + 1 * 1 = (2 : Int)) /\ (1 + 4 * 4 = (17 : Int)) /\ (1 + 5 * 5 = (26 : Int)) /\
    (3 * (3 - 1) = (6 : Int)) := by
  decide
