-- Prove2me | solution 2 for AaronsonAmbainis.Dual.slack_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:39:15.809101+00:00
-- url     : https://prove2.me/submissions/017cfd88-5fe2-4774-99a7-77f6b2c497c3

import Definitions.hex_9c.hex_a5.Def_AaronsonAmbainis_RowDefs
import Definitions.hex_5e.hex_82.Def_AaronsonAmbainis_Dual_Sets
set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Dual
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι]
theorem solution (t : Finset ι → ℝ) : Continuous (slack t) := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
