-- Prove2me | solution 1 for Scott1982.InfoSys.vRhs_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:10.785857+00:00
-- url     : https://prove2.me/submissions/c87d9cb1-56cd-4e8d-818d-8862edbdb6fd

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution : vRhs = productSystem vSystem vSystem := rfl
end Scott1982.InfoSys
