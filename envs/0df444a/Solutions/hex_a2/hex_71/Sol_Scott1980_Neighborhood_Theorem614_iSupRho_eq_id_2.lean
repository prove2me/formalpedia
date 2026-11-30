-- Prove2me | solution 2 for Scott1980.Neighborhood.Theorem614.iSupRho_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:03:57.497229+00:00
-- url     : https://prove2.me/submissions/857b8378-e971-4d87-b8d2-77855d330e17

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_74.hex_10.Thm_Scott1980_Neighborhood_ApproximableMap_idMap_rel
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.idMap_rel



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}
namespace Scott1980.Neighborhood.Theorem614
theorem _root_.solution (s : Setup.{w}) : iSupRho s = idMap (colim s) := by
  apply ApproximableMap.ext
  intro X Y
  rw [idMap_rel]
  constructor
  · rintro ⟨n, hr⟩
    rw [rho_rel] at hr
    obtain ⟨hcX, hcY, z, _, hXz, hzY⟩ := hr
    exact ⟨hcX, hcY, hXz.trans hzY⟩
  · rintro ⟨hcX, hcY, hXY⟩
    obtain ⟨n, hX⟩ := hcX
    exact ⟨n, (rho_rel s n).mpr ⟨⟨n, hX⟩, hcY, X, hX, subset_rfl, hXY⟩⟩
end Scott1980.Neighborhood.Theorem614
