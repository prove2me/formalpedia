-- Prove2me | solution 3 for AaronsonAmbainis.Dual.slack_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:15.026217+00:00
-- url     : https://prove2.me/submissions/4503a13d-32b6-450d-8364-3cb0b917671e

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_5e.hex_82.Def_AaronsonAmbainis_Dual_Sets
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Dual
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]
theorem solution (t : Finset ι → ℝ) : Continuous (slack t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold slack; first | fun_prop | continuity | measurability | simp_all | aesop)
