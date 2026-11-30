-- Prove2me | solution 1 for Scott1982.InfoSys.funion_insert
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:10:10.930136+00:00
-- url     : https://prove2.me/submissions/06527ced-3b8d-46d8-98cf-e00c4ca98ef7

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_de.hex_ad.Def_Scott1982_Definition22
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α : Type*} [DecidableEq α] (sys : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution (u : Finset α) (a : α) (t : Finset α) :
    u ∪' insert a t = insert a (u ∪' t) := by
  ext x
  constructor
  · intro hx
    rcases mem_funion.mp hx with hu | hins
    · exact Finset.mem_insert_of_mem (mem_funion.mpr (Or.inl hu))
    · rcases Finset.mem_insert.mp hins with ha | ht
      · exact Finset.mem_insert.mpr (Or.inl ha)
      · exact Finset.mem_insert_of_mem (mem_funion.mpr (Or.inr ht))
  · intro hx
    rcases Finset.mem_insert.mp hx with ha | h
    · exact mem_funion.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl ha)))
    · rcases mem_funion.mp h with hu | ht
      · exact mem_funion.mpr (Or.inl hu)
      · exact mem_funion.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr ht)))
end Scott1982.InfoSys
