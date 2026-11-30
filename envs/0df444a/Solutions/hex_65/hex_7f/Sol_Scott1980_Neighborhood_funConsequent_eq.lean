-- Prove2me | solution 1 for Scott1980.Neighborhood.funConsequent_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:06.079385+00:00
-- url     : https://prove2.me/submissions/4608dbf4-41c3-4b57-89bb-775e1f273b5b

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Theorems.hex_26.hex_0e.Thm_Scott1980_Neighborhood_interList_X_eq_interFrom

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
namespace Scott1980.Neighborhood
theorem _root_.solution (sub : List ℕ) :
    interList V₁.master (sub.map (fun e => P₁.X e.unpair.2))
      = interFrom P₁ V₁.master (sub.map (fun e => e.unpair.2)) := by
  rw [← interList_X_eq_interFrom P₁, List.map_map]; rfl
end Scott1980.Neighborhood
