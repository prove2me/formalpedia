-- Prove2me | solution 1 for YMGWWPhase.gww_third_order_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:48:25.305415+00:00
-- url     : https://prove2.me/submissions/e962d0eb-e5c1-4b24-9b7f-59a4d8006c9b

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem solution :
    (8 : Int) = 8 /\ (-8 : Int) = -8 /\ (12 : Int) = 12 /\ (-24 : Int) - (-20 : Int) = -4 := by
  decide
