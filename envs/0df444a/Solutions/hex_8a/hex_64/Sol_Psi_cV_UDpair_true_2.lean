-- Prove2me | solution 2 for Psi.cV_UDpair_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:03.64946+00:00
-- url     : https://prove2.me/submissions/4a39c10a-41a1-4d8a-9088-495f4fcebffc

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution : countValleys [true, false] true = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
