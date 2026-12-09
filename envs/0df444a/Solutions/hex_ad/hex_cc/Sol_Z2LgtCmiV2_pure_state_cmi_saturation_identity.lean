-- Prove2me | solution 1 for Z2LgtCmiV2.pure_state_cmi_saturation_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:07:42.749317+00:00
-- url     : https://prove2.me/submissions/406cd68d-01ac-46e0-8865-3975bc60b40a

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution
    (sA sC sB sAB sBC sAC sABC : Int)
    (hAB : sAB = sC) (hBC : sBC = sA) (hB : sB = sAC) (hABC : sABC = 0) :
    (sAB + sBC - sB - sABC) = (sA + sC - sAC) := by
  omega
