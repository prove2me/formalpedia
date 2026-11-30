-- Prove2me | solution 1 for Scott1982.InfoSys.directedSup_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:15:21.469138+00:00
-- url     : https://prove2.me/submissions/f8d12569-da9d-4eee-96f4-b9ba5fb676f7

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_35.hex_1c.Def_Scott1982_Factoid43
import Definitions.hex_79.hex_54.Def_Scott1982_Factoid44
import Theorems.hex_f8.hex_13.Thm_Scott1982_InfoSys_familySup_le


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (S : Set sys.Element) (hne : S.Nonempty) (hdir : sys.IsDirected S)
    {z : sys.Element} (h : ∀ x ∈ S, x ≤ z) : sys.directedSup S hne hdir ≤ z :=
  sys.familySup_le S (sys.finitelyConsistent_of_directed S hne hdir) h
end Scott1982.InfoSys
