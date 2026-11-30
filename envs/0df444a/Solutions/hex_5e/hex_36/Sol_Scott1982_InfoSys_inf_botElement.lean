-- Prove2me | solution 1 for Scott1982.InfoSys.inf_botElement
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:43.228129+00:00
-- url     : https://prove2.me/submissions/e18b11c1-478d-4288-af4a-5565fdd79e01

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_80.hex_52.Thm_Scott1982_InfoSys_inf_comm
import Theorems.hex_86.hex_ef.Thm_Scott1982_InfoSys_botElement_inf

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : sys.inf x sys.botElement = sys.botElement := by
  rw [sys.inf_comm, sys.botElement_inf]
end Scott1982.InfoSys
