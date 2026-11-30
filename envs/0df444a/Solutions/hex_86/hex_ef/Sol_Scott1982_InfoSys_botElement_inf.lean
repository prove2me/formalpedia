-- Prove2me | solution 1 for Scott1982.InfoSys.botElement_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:16:58.237304+00:00
-- url     : https://prove2.me/submissions/aa00009b-dbbf-4408-ba20-0e574239613f

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_c9.hex_b9.Thm_Scott1982_InfoSys_le_iff_inf_eq
import Theorems.hex_e5.hex_a5.Thm_Scott1982_InfoSys_botElement_le


set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : sys.inf sys.botElement x = sys.botElement :=
  (sys.le_iff_inf_eq (x := sys.botElement) (y := x)).1 (sys.botElement_le x)
end Scott1982.InfoSys
