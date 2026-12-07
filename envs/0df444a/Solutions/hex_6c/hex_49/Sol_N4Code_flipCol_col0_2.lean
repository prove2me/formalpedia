-- Prove2me | solution 2 for N4Code.flipCol_col0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:07.736102+00:00
-- url     : https://prove2.me/submissions/97b704ad-f2c9-47d8-a275-9265c8fbc5f3

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
theorem solution : flipCol col0 = col15 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
