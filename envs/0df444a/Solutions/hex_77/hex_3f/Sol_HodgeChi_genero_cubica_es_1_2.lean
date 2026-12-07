-- Prove2me | solution 2 for HodgeChi.genero_cubica_es_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:08.943811+00:00
-- url     : https://prove2.me/submissions/5e477623-1078-43b6-ac1c-790e4a56c81e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 2 1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
