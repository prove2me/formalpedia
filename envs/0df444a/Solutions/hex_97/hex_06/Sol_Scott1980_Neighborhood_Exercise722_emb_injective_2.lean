-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.emb_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:50:35.790076+00:00
-- url     : https://prove2.me/submissions/a5510df9-69dd-4a20-9e7e-4ac1711313bb

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution : Function.Injective emb := by
  intro σ τ h
  have hmem : (emb τ).mem {σ} := h ▸ (⟨InS.singleton σ, rfl⟩ : (emb σ).mem {σ})
  exact (Set.mem_singleton_iff.mp hmem.2).symm
end Scott1980.Neighborhood.Exercise722
