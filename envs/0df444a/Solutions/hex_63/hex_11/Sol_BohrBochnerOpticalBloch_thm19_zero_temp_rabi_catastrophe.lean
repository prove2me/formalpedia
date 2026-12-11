-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm19_zero_temp_rabi_catastrophe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:38:07.104281+00:00
-- url     : https://prove2.me/submissions/aefde4c1-e44a-4493-8cf8-a331dfcbc0de

import Mathlib

theorem solution (gd gp Om k : Int)
    (hgd : 0 < gd) (hOm : Om ≠ 0) :
    (0 < gp -> 0 * (4 * gp * gp - 2 * k * gp) - (Om * gp) * (Om * gp) < 0) /\
    (gp = 0 -> 0 * (gd * gd - 2 * k * gd) - (Om * gd) * (Om * gd) < 0) := by
  have h1 : 0 < Om * Om := mul_self_pos.mpr hOm
  constructor
  · intro h
    have : 0 < gp * gp := mul_pos h h
    nlinarith [mul_pos h1 this]
  · intro h
    have : 0 < gd * gd := mul_pos hgd hgd
    nlinarith [mul_pos h1 this]
