-- Prove2me | solution 2 for FairSelling.util_swapOutcome
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:44:24.297566+00:00
-- url     : https://prove2.me/submissions/e9496fbd-506c-4ab9-bd9a-844d3b6f5337

import Mathlib
import Definitions.hex_4b.hex_3a.Def_RequestProject_SmallN
import Definitions.hex_63.hex_1c.Def_RequestProject_TwoAgents
set_option autoImplicit true
open scoped BigOperators
open FairSelling
variable {G : Type*} [Fintype G] [DecidableEq G]
omit [Fintype G] [DecidableEq G]
theorem solution (w : G → ℝ) (o : Outcome G 2) (j : Fin 2) :
    util w (swapOutcome o) j = util w o (Equiv.swap 0 1 j) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
