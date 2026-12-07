-- Prove2me | solution 4 for Scott1982.InfoSys.lamRhs_eq_sum_function
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:13.982093+00:00
-- url     : https://prove2.me/submissions/adcbed84-f9a6-4021-8c86-5965356cdd55

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
theorem solution :
    lamRhs A = sumSystem A (functionSystem (lambdaSystem A) (lambdaSystem A)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
