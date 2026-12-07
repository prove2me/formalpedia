-- Prove2me | solution 3 for Scott1982.InfoSys.treeRhs_eq_sum_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:46.430112+00:00
-- url     : https://prove2.me/submissions/50c45f0f-fc73-4302-9186-d31f96445744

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
    treeRhs A = sumSystem A (productSystem (treeSystem A) (treeSystem A)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
