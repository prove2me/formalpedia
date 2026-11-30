-- Prove2me | solution 2 for Scott1982.InfoSys.lamRhs_eq_sum_function
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T14:48:27.40086+00:00
-- url     : https://prove2.me/submissions/4fc76e4e-df57-4d51-a70e-eec4e1f22afe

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
    lamRhs A = sumSystem A (functionSystem (lambdaSystem A) (lambdaSystem A)) := rfl
