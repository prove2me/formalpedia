-- Prove2me | solution 1 for Scott1982.InfoSys.treeRhs_eq_sum_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:27:51.901418+00:00
-- url     : https://prove2.me/submissions/91c5fefd-ca28-4466-b9e5-cb002885099d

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
namespace Scott1982.InfoSys
theorem _root_.solution :
    treeRhs A = sumSystem A (productSystem (treeSystem A) (treeSystem A)) :=
  rfl
end Scott1982.InfoSys
