-- Prove2me | solution 2 for Psi.numN_cons_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:35.583078+00:00
-- url     : https://prove2.me/submissions/51776996-f0e1-41be-b269-bd6f7cdd8538

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numN (false :: t) = numN t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
