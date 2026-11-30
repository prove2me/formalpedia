-- Prove2me | solution 1 for Scott1982.InfoSys.inf_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:16:55.369616+00:00
-- url     : https://prove2.me/submissions/4cfab320-7a75-46ed-bc95-9bede0256618

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41
import Theorems.hex_9e.hex_7e.Thm_Scott1982_InfoSys_inf_le_left
import Theorems.hex_c0.hex_c7.Thm_Scott1982_InfoSys_inf_le_right
import Theorems.hex_20.hex_c8.Thm_Scott1982_InfoSys_le_inf

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x y : sys.Element) : sys.inf x y = sys.inf y x := by
  refine le_antisymm ?_ ?_
  · exact sys.le_inf (sys.inf_le_right x y) (sys.inf_le_left x y)
  · exact sys.le_inf (sys.inf_le_right y x) (sys.inf_le_left y x)
end Scott1982.InfoSys
