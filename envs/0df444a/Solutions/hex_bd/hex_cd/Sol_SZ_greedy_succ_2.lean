-- Prove2me | solution 2 for SZ.greedy_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:02:43.14104+00:00
-- url     : https://prove2.me/submissions/7ed5bd2a-dce2-4c6d-a262-b825116b3ea1

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.Field.Basic
import Definitions.hex_9e.hex_07.Def_SZ_Tijdeman
set_option autoImplicit false
open SZ
variable {α : ℝ}
theorem solution (α : ℝ) (n : ℕ) :
    greedy α (n + 1) = 2 * ⌈α * (greedy α n : ℝ) / 2⌉ := by 
  rfl
