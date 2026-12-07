-- Prove2me | solution 2 for Psi.filterF_replicate_true
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:34:41.258765+00:00
-- url     : https://prove2.me/submissions/caa82bfa-6894-4b80-ba8a-cdeb17543f5e

import Definitions.hex_3c.hex_6f.Def_RequestProject_Psi_Defs
import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
set_option autoImplicit true
open Psi
theorem solution (n : Nat) :
    ((List.replicate n true).filter (· = false)).length = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
