-- Prove2me | solution 2 for HodgeChi.h21_quintica_de_formula_general
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:13.89859+00:00
-- url     : https://prove2.me/submissions/a00293a7-6c3c-4f09-ae7e-92887c27ac4e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution :
    (4 - chi3 5) / 2 - (pg 4 3 : Int) = 101 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
