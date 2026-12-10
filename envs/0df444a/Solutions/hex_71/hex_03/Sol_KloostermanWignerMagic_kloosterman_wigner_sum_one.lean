-- Prove2me | solution 1 for KloostermanWignerMagic.kloosterman_wigner_sum_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:42:42.325085+00:00
-- url     : https://prove2.me/submissions/ee2047bc-035f-48f6-bedb-96b45db0eafb

import Mathlib.Tactic

theorem solution (p eps : Int) (heps : eps * eps = 1) :
    eps * (p - 1) - 2 * eps * (p - 1) + (p - 1) * eps * (p * eps + 1) = p * (p - 1) := by
  linear_combination (p * (p - 1)) * heps
