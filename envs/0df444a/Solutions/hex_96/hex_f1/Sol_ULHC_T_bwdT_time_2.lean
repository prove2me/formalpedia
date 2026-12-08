-- Prove2me | solution 2 for ULHC.T.bwdT_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:45:56.134889+00:00
-- url     : https://prove2.me/submissions/d20c58eb-e81a-4453-97db-e27539de9e34

import Definitions.hex_d9.hex_77.Def_ULHC_Timed_Conn
import Definitions.hex_46.hex_af.Def_ULHC_CostTwoFactor
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
set_option autoImplicit true
open ULHC ULHC.T
open Finset TF
theorem solution (V : Finset Pt) (F : Finset Edge) (L : Finset Pt) (v : Pt) (e : Edge) :
    (bwdT V F L v e).time = 8 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
