-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.monoFix_preFix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:05:18.392135+00:00
-- url     : https://prove2.me/submissions/1e34f337-a7d4-4804-ad7e-fa84c1f49ccf

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Theorems.hex_eb.hex_12.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le_preFix
import Theorems.hex_e0.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sInf


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) {a : V.Element}
    (ha : f a ≤ a) : f (monoFix f ha) ≤ monoFix f ha := by
  apply V.le_sInf (preFix f) ⟨a, ha⟩
  intro x hx
  exact le_trans (hf (monoFix_le_preFix f ha hx)) hx
end Scott1980.Neighborhood.NeighborhoodSystem
