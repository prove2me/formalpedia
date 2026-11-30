-- Prove2me | solution 2 for Scott1982.InfoSys.vRhs_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @timmy
-- created : 2026-11-30T15:01:26.648827+00:00
-- url     : https://prove2.me/submissions/4d21c485-4473-4f40-a2db-f0eadabc9611

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false

theorem solution : vRhs = productSystem vSystem vSystem := rfl

/-! ## The universal domain `U` (Scott (7)–(10)) -/
