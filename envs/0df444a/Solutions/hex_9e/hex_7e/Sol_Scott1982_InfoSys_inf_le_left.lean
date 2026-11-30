-- Prove2me | solution 1 for Scott1982.InfoSys.inf_le_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:12:06.306294+00:00
-- url     : https://prove2.me/submissions/96e5a3b3-b04a-4ceb-b5e7-4b0fb10ac007

import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_65.hex_b5.Def_Scott1982_Factoid41

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x y : sys.Element) : sys.inf x y ≤ x :=
  Set.inter_subset_left
end Scott1982.InfoSys
