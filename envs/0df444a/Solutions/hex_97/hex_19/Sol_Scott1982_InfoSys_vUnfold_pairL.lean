-- Prove2me | solution 1 for Scott1982.InfoSys.vUnfold_pairL
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:29:06.51789+00:00
-- url     : https://prove2.me/submissions/f39fff31-e299-4e56-aff4-82b75f7a7323

import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Definitions.hex_56.hex_5d.Def_Scott1982_Factoid83

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
namespace Scott1982.InfoSys
theorem _root_.solution (x : VToken) :
    vUnfold (.pairL x) = ⟨(x, .bot), Or.inr rfl⟩ := rfl
end Scott1982.InfoSys
