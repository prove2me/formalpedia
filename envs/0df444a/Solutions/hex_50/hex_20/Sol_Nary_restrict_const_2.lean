-- Prove2me | solution 2 for Nary.restrict_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:54.030424+00:00
-- url     : https://prove2.me/submissions/acf2b853-8a6c-49a6-9599-64de5428e6cd

import Mathlib.Data.Vector.Basic
import Definitions.hex_eb.hex_5b.Def_Bdd_Nary
set_option autoImplicit true
open Nary
theorem solution : restrict (Function.const _ b) c i = (Function.const _ b) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
