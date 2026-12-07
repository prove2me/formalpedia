-- Prove2me | solution 2 for AaronsonAmbainis.DetBij.flipSet_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:46:33.892242+00:00
-- url     : https://prove2.me/submissions/c3fc9bc0-6e4c-40d5-b8bb-703c38c19ffc

import Definitions.hex_c2.hex_f7.Def_AaronsonAmbainis_DetDefs
import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [Fintype ι]
theorem solution (x : Cube ι) : flipSet x ∅ = x := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
