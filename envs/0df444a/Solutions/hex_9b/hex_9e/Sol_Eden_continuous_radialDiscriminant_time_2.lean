-- Prove2me | solution 2 for Eden.continuous_radialDiscriminant_time
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:48:24.407359+00:00
-- url     : https://prove2.me/submissions/fe6d4313-d853-4ed3-9def-b6b9104daae7

import Definitions.hex_4d.hex_4b.Def_Eden_ScalarFlow
import Mathlib.Tactic.FunProp
import Definitions.hex_d2.hex_59.Def_Eden_ScalarCalculus
set_option autoImplicit true
noncomputable section
open scoped Topology
open Filter
open Eden
theorem solution (s : ℝ) :
    Continuous (fun t => radialDiscriminant t s) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
