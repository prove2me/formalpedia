-- Prove2me | solution 2 for Scott1980.Neighborhood.NeighborhoodSystem.tokenSystem_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:23:30.193673+00:00
-- url     : https://prove2.me/submissions/2f70b9aa-fe38-4e45-8733-29da3462e42b

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
namespace Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution : V.tokenSystem.IsPositive := by
  rintro S T ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
  rw [V.bracket_inter hX hY]
  constructor
  · rintro ⟨W, hW, hWeq⟩
    rw [hWeq]
    exact ⟨V.principal hW, V.principal_mem_bracket hW⟩
  · rintro ⟨x, hx⟩
    exact ⟨X ∩ Y, x.sub hx, rfl⟩
end Scott1980.Neighborhood.NeighborhoodSystem
