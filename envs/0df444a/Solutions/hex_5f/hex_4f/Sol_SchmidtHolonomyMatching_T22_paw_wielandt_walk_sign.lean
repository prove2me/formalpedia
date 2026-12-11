-- Prove2me | solution 1 for SchmidtHolonomyMatching.T22_paw_wielandt_walk_sign
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:36:36.613536+00:00
-- url     : https://prove2.me/submissions/771cb4ad-110a-4ee6-ab61-2bcbf7e510e5

import Mathlib.Tactic

theorem solution :
    (1 : Int) * 1 * (-1) * 1 * 1 * 1 = -1 := by norm_num
