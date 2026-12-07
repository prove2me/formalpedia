-- Prove2me | solution 2 for HodgeChi.genero_cuartica
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:06.413639+00:00
-- url     : https://prove2.me/submissions/fda0adc4-3558-4cb9-960f-85e39f1f3035

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 3 1 = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
