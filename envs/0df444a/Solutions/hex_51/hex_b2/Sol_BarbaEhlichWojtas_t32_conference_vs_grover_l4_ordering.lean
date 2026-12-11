-- Prove2me | solution 1 for BarbaEhlichWojtas.t32_conference_vs_grover_l4_ordering
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:52:58.52378+00:00
-- url     : https://prove2.me/submissions/bb06c77e-002f-481e-9780-f1abd5dc77b3

import Mathlib

theorem solution :
    (50 : Int) < 57 ∧
    (57 : Int) * 25 < 29 * 50 ∧
    (29 : Int) * 5 < 6 * 25 ∧
    (6 : Int) * 9 < 11 * 5 := by
  norm_num
