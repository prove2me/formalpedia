-- Prove2me | solution 3 for Scott1982.InfoSys.vRhs_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:51.614944+00:00
-- url     : https://prove2.me/submissions/e67820b6-ec92-4f89-8a28-7f6e88d0319c

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
theorem solution : vRhs = productSystem vSystem vSystem := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
