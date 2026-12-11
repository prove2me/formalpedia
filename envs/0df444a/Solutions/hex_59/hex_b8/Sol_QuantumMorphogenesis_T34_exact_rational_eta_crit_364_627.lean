-- Prove2me | solution 1 for QuantumMorphogenesis.T34_exact_rational_eta_crit_364_627
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:23:32.364542+00:00
-- url     : https://prove2.me/submissions/1d084af5-4584-45fa-ac12-47a47b6b2d33

import Mathlib

theorem solution :
    (1456 : Int) * 627 = 364 * 2508 ∧
    5805 * 627 < 364 * 10000 ∧
    364 * 10000 < 5806 * 627 := by norm_num
