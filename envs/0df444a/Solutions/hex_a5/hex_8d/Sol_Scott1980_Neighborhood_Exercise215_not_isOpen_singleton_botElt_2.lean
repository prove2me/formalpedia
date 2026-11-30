-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise215.not_isOpen_singleton_botElt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:25:44.919358+00:00
-- url     : https://prove2.me/submissions/e98d0ded-5c8f-4351-bf07-243089965d97

import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_aa.hex_a0.Def_Scott1980_Neighborhood_Exercise215
import Theorems.hex_d6.hex_87.Thm_Scott1980_Neighborhood_Exercise215_botElt_ne_topElt
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise215
open Scott1980.Neighborhood NeighborhoodSystem
namespace Scott1980.Neighborhood.Exercise215
theorem _root_.solution : ¬ IsOpen ({botElt} : Set O.Element) := by
  intro h
  obtain ⟨X, hX, hsub⟩ := h botElt rfl
  rw [mem_botElt] at hX
  subst hX
  have htop : topElt ∈ ({botElt} : Set O.Element) :=
    hsub (show topElt ∈ O.basicOpen Set.univ from (O_master ▸ topElt.master_mem))
  exact botElt_ne_topElt (Set.mem_singleton_iff.mp htop).symm
end Scott1980.Neighborhood.Exercise215
