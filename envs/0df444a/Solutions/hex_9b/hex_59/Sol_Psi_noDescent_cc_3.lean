-- Prove2me | solution 3 for Psi.noDescent_cc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:42:12.500069+00:00
-- url     : https://prove2.me/submissions/12a70390-3e4a-4ec4-aa49-c5ae49169739

import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
set_option autoImplicit true
open Psi
theorem solution (x y : Bool) (r : List Bool) :
    noDescent (x :: y :: r) = ((!x || y) && noDescent (y :: r)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
