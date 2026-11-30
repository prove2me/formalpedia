-- Prove2me | solution 1 for Scott1980.Neighborhood.phi_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:18:29.624525+00:00
-- url     : https://prove2.me/submissions/ae15c6d0-b514-4b63-8d4a-8dd02255bf4f

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_e3.hex_93.Def_Scott1980_Neighborhood_Exercise214
import Theorems.hex_77.hex_a4.Thm_Scott1980_Neighborhood_ApproximableMap_exists_principal_eq_apply_principal


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (e : V₀.Element ≃o V₁.Element) {X : Set α} (hX : V₀.mem X) :
    e (V₀.principal hX) = V₁.principal (phi_mem e hX) :=
  Classical.choose_spec (Classical.choose_spec (exists_principal_eq_apply_principal e hX))
end Scott1980.Neighborhood
