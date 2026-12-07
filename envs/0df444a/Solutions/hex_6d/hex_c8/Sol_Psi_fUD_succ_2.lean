-- Prove2me | solution 2 for Psi.fUD_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:01.376644+00:00
-- url     : https://prove2.me/submissions/23a23a0f-f60f-4209-bd00-c989b459b509

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (a : Nat) : fUD (a+1) = [true, false] ++ fUD a := by 
  rfl
