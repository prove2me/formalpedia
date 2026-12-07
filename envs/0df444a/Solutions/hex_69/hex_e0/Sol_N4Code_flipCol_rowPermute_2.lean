-- Prove2me | solution 2 for N4Code.flipCol_rowPermute
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:55:31.155198+00:00
-- url     : https://prove2.me/submissions/9e67838f-71ea-483e-b642-c7e430157275

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution (ρ : Equiv (Fin 4) (Fin 4)) (c : Column) :
    flipCol (rowPermute ρ c) = rowPermute ρ (flipCol c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
