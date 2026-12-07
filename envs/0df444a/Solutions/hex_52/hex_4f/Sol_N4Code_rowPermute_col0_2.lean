-- Prove2me | solution 2 for N4Code.rowPermute_col0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:07.67218+00:00
-- url     : https://prove2.me/submissions/7043d85b-0758-487a-8415-9703f4281977

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (ρ : Equiv (Fin 4) (Fin 4)) : rowPermute ρ col0 = col0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
