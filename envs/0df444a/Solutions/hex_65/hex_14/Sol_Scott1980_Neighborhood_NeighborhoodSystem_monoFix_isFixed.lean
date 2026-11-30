-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.monoFix_isFixed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:11:07.111333+00:00
-- url     : https://prove2.me/submissions/98ed2f1d-bdee-48bc-9a00-3f364f5e114d

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Theorems.hex_eb.hex_12.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le_preFix
import Theorems.hex_af.hex_bf.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_preFix

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) {a : V.Element}
    (ha : f a ≤ a) : f (monoFix f ha) = monoFix f ha := by
  have hfb : f (monoFix f ha) ≤ monoFix f ha := monoFix_preFix f hf ha
  have hbf : monoFix f ha ≤ f (monoFix f ha) :=
    monoFix_le_preFix f ha (hf hfb)
  exact le_antisymm hfb hbf
end Scott1980.Neighborhood.NeighborhoodSystem
