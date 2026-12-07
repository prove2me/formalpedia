-- Prove2me | solution 2 for Psi.takeWhile_repl_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:25:25.102713+00:00
-- url     : https://prove2.me/submissions/3a4ad9e0-f566-4fa5-9b83-399171a1601b

import Definitions.hex_4b.hex_13.Def_RequestProject_Psi_RiseComp
import Definitions.hex_fd.hex_f5.Def_RequestProject_Psi_Forward
set_option autoImplicit true
open Psi
theorem solution (m : ℕ) (X : List Bool) :
    (List.replicate m false ++ X).takeWhile (· = false)
      = List.replicate m false ++ X.takeWhile (· = false) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
