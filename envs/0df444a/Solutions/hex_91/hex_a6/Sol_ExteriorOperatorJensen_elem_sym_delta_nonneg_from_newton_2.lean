-- Prove2me | solution 2 for ExteriorOperatorJensen.elem_sym_delta_nonneg_from_newton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:13:50.692132+00:00
-- url     : https://prove2.me/submissions/af3dc303-8bd3-4971-bf21-eb7fdfbfb4f4

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem solution (d r Delta er1_sq : Int)
    (hd : 2 ≤ d) (_hr1 : 1 ≤ r) (_hr2 : r ≤ d - 1)
    (hnewt : (d - 1) * er1_sq ≤ r * (d - r) * Delta) (her1 : 0 ≤ er1_sq) :
    0 ≤ r * (d - r) * Delta := by
  have h1 : 0 ≤ (d - 1) * er1_sq := Int.mul_nonneg (by omega) her1
  omega
