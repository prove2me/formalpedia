-- Prove2me | solution 1 for Scott1982.InfoSys.factoid_3_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:33.657753+00:00
-- url     : https://prove2.me/submissions/961c1275-3fe6-4328-977e-2cdcfd940bd3

import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_cc.hex_3b.Def_Scott1982_Factoid32
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty


set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (x : sys.Element) : sys.bot ∈ x.carrier := by
  have hempty : (↑(∅ : Finset α) : Set α) ⊆ x.carrier := by
    intro a ha
    exact False.elim (Finset.notMem_empty a (Finset.mem_coe.1 ha))
  have hEnt : sys.Ent ∅ sys.bot := sys.ent_bot sys.con_empty
  exact x.closed ∅ sys.bot hempty hEnt
end Scott1982.InfoSys
