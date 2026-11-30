-- Prove2me | solution 1 for Scott1982.InfoSys.entSet_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:11:06.389152+00:00
-- url     : https://prove2.me/submissions/de775441-8652-41ec-8fff-7f5bd54f09af

import Definitions.hex_04.hex_bf.Def_Scott1982_InfoSys
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22

set_option autoImplicit true
open Scott1982
open Scott1982.InfoSys
universe u
variable {α : Type u} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution {u : Finset α} {X : α} :
    sys.EntSet u {X} ↔ sys.Ent u X := by
  constructor
  · intro h
    exact h X (Finset.mem_singleton_self X)
  · intro h Y hY
    rw [Finset.mem_singleton] at hY
    subst hY
    exact h
end Scott1982.InfoSys
