-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.exists_least_fixedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:10.553805+00:00
-- url     : https://prove2.me/submissions/7f5409cb-179a-47ce-acc3-9ee4116265dc

import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Theorems.hex_f2.hex_1a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_exists_maximal_fixedPoint
import Theorems.hex_65.hex_14.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_isFixed
import Theorems.hex_8f.hex_4f.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_least


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution (f : V.Element → V.Element) (hf : Monotone f) :
    ∃ b, f b = b ∧ ∀ y, f y = y → b ≤ y := by
  obtain ⟨m, hfm, _⟩ := exists_maximal_fixedPoint f hf
  exact ⟨monoFix f (le_of_eq hfm), monoFix_isFixed f hf (le_of_eq hfm),
    fun y hy => monoFix_least f (le_of_eq hfm) hy⟩
end Scott1980.Neighborhood.NeighborhoodSystem
