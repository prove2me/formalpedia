-- Prove2me | solution 2 for Psi.numE_cons_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:21.223001+00:00
-- url     : https://prove2.me/submissions/b56bf801-21b8-4656-bdec-7b90c7193ed4

import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
import Definitions.hex_e9.hex_bf.Def_RequestProject_Psi_Area
set_option autoImplicit true
open Psi
theorem solution (t : List Bool) : numE (false :: t) = numE t + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
