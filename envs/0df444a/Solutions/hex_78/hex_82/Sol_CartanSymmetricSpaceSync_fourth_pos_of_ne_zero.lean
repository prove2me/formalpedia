-- Prove2me | solution 1 for CartanSymmetricSpaceSync.fourth_pos_of_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:36:29.263522+00:00
-- url     : https://prove2.me/submissions/1cd6eab4-eddc-41ff-8284-87e287dc4daf

import Theorems.hex_69.hex_ad.Thm_CartanSymmetricSpaceSync_sq_pos_of_ne_zero

open CartanSymmetricSpaceSync

theorem solution {x : Int} (hx : x ≠ 0) : 0 < (x * x) * (x * x) :=
  sq_pos_of_ne_zero (Int.ne_of_gt (sq_pos_of_ne_zero hx))
