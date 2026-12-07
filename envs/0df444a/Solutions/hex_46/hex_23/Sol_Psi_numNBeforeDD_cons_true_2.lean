-- Prove2me | solution 2 for Psi.numNBeforeDD_cons_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:58.471495+00:00
-- url     : https://prove2.me/submissions/b1d03f39-fe93-4660-9852-0b371d1f47c1

import Definitions.hex_5d.hex_d4.Def_RequestProject_Psi_Inverse
import Definitions.hex_42.hex_76.Def_RequestProject_Psi_Bijection
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    numNBeforeDD (true :: r) = numNBeforeDD r + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
