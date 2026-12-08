-- Prove2me | solution 2 for ULHC.T.isCellT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:55.780478+00:00
-- url     : https://prove2.me/submissions/004638f9-2990-4e0d-b8b5-ccb883ee6fd9

import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (V : Finset Pt) (c : Pt) : (isCellT V c).time = 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
