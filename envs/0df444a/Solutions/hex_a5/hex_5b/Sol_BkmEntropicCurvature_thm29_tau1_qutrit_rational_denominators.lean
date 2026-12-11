-- Prove2me | solution 1 for BkmEntropicCurvature.thm29_tau1_qutrit_rational_denominators
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:21:16.636481+00:00
-- url     : https://prove2.me/submissions/dacea91e-20eb-4656-99cd-ede8caf805f8

import Mathlib

theorem solution :
    (1 + 1 * 1 = (2 : Int)) /\ (1 + 4 * 4 = (17 : Int)) /\ (1 + 5 * 5 = (26 : Int)) /\
    (3 * (3 - 1) = (6 : Int)) := by norm_num
