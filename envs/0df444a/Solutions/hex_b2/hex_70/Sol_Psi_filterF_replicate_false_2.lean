-- Prove2me | solution 2 for Psi.filterF_replicate_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:58.167403+00:00
-- url     : https://prove2.me/submissions/9be5aee3-b5bd-4187-a01f-a8da19a97e93

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (n : Nat) :
    ((List.replicate n false).filter (· = false)).length = n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
