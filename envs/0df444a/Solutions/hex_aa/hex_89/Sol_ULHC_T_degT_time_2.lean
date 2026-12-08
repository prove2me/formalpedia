-- Prove2me | solution 2 for ULHC.T.degT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:30:52.144483+00:00
-- url     : https://prove2.me/submissions/d45f10dc-88c9-476e-b4e8-2e4d30df677f

import Definitions.hex_07.hex_99.Def_ULHC_Timed_TimeM
import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (F : Finset Edge) (p : Pt) : (degT F p).time = 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
