-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_consistent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:15.006273+00:00
-- url     : https://prove2.me/submissions/3ce66352-7162-4025-a092-57ddd78ea52f

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
import Theorems.hex_f8.hex_90.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_le

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) {s : V.Element} (hs : s ∈ S) :
    ∃ ub, optimalFix f hf S hS hfix ≤ ub ∧ s ≤ ub :=
  ⟨s, optimalFix_le f hf S hS hfix hs, le_refl s⟩
end Scott1980.Neighborhood.NeighborhoodSystem
