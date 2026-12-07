-- Prove2me | solution 2 for Psi.firstDDidx_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:58.34997+00:00
-- url     : https://prove2.me/submissions/6bd069da-cad9-42fd-83f6-b150e394f590

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (r : List Bool) :
    firstDDidx (true :: r) = (firstDDidx r).map (· + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
