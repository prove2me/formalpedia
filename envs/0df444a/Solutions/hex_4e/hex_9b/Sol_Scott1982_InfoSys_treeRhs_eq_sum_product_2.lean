-- Prove2me | solution 2 for Scott1982.InfoSys.treeRhs_eq_sum_product
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:43.973765+00:00
-- url     : https://prove2.me/submissions/179f5ae5-4bd7-4630-9799-e6c62fa739e3

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_1a.hex_f0.Def_Scott1982_Factoid81
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)

theorem solution :
    treeRhs A = sumSystem A (productSystem (treeSystem A) (treeSystem A)) := rfl
