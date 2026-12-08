-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.theorem_7_3_iii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:45:31.318586+00:00
-- url     : https://prove2.me/submissions/5451665e-f4f2-42d2-a458-e271e8a36553

import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Definitions.hex_d0.hex_2f.Def_Scott1976_DataTypesAsLattices_Functionality
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution :
    Scomb = graph (fun u => graph (fun v =>
      graph (fun x => funOf (funOf u x) (funOf v x)))) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
