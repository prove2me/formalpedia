-- Prove2me | solution 2 for Sensitivity.BoolFun.sensitiveAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:54:18.395999+00:00
-- url     : https://prove2.me/submissions/3456bcfb-02fb-48c2-9e36-9c012137aabc

import Definitions.hex_9a.hex_d7.Def_Sensitivity_Defs
import Definitions.hex_a0.hex_0b.Def_Sensitivity_Basic
set_option autoImplicit false
open Sensitivity
variable {n : ℕ}
theorem solution (f : BoolFun n) (x : Fin n → Bool) (i : Fin n) :
    f.sensitiveAt x i ↔ f (flipBit x i) ≠ f x := by 
  first | exact Iff.rfl | rfl | simp | tauto
