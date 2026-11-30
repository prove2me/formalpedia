-- Prove2me | solution 1 for Scott1982.InfoSys.compOp_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:23:18.621521+00:00
-- url     : https://prove2.me/submissions/0537284e-37f3-4c30-ac6b-5e2717eb2187

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
import Definitions.hex_d0.hex_31.Def_Scott1982_Factoid76
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_8d.hex_b4.Thm_Scott1982_InfoSys_ApproximableMap_mem_toElement
import Theorems.hex_02.hex_69.Thm_Scott1982_InfoSys_uncurry_curryMap
attribute [local simp] Scott1982.Constructive.mem_funion
attribute [local simp] Scott1982.InfoSys.ApproximableMap.mem_toElement



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
open ApproximableMap
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β) (C : InfoSys γ)
namespace Scott1982.InfoSys
theorem _root_.solution :
    uncurryMap (productSystem (functionSystem B C) (functionSystem A B)) A C (compOp A B C) =
      compOpUncurry A B C := by
  simp only [compOp, uncurry_curryMap]
end Scott1982.InfoSys
