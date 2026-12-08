-- Prove2me | solution 2 for ULHC.T.latOKT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:33:12.739267+00:00
-- url     : https://prove2.me/submissions/6ab0f723-21c8-4a5c-9d4e-a60e0487e04e

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (F : Finset Edge) (c : Pt) (s : Side) (j : ℕ) : (latOKT F c s j).time = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
