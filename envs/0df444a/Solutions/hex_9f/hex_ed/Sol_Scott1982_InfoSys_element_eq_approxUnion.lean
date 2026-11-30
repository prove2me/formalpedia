-- Prove2me | solution 1 for Scott1982.InfoSys.element_eq_approxUnion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:25:23.730458+00:00
-- url     : https://prove2.me/submissions/464fecb8-fb24-44f1-9990-97f97092393f

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_90.hex_f9.Def_Scott1982_Factoid35
import Definitions.hex_e3.hex_9e.Def_Scott1982_Factoid36
import Theorems.hex_0e.hex_61.Thm_Scott1982_InfoSys_mem_element_iff_mem_closure

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : x.carrier = sys.approxUnion x := by
  ext a
  exact sys.mem_element_iff_mem_closure x a
end Scott1982.InfoSys
