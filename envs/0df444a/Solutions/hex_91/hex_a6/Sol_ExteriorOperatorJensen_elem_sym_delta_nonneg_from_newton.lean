-- Prove2me | solution 1 for ExteriorOperatorJensen.elem_sym_delta_nonneg_from_newton
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:08:03.372737+00:00
-- url     : https://prove2.me/submissions/1b2865f8-5c19-49c8-ad4e-19b54b1f0b3d

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen
theorem solution (d r Delta er1_sq : Int)
    (hd : 2 ≤ d) (_hr1 : 1 ≤ r) (_hr2 : r ≤ d - 1)
    (hnewt : (d - 1) * er1_sq ≤ r * (d - r) * Delta) (her1 : 0 ≤ er1_sq) :
    0 ≤ r * (d - r) * Delta := by
  exact Int.le_trans (Int.mul_nonneg (by omega) her1) hnewt
