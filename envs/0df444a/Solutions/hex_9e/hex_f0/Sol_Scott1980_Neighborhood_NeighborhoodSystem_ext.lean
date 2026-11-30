-- Prove2me | solution 1 for Scott1980.Neighborhood.NeighborhoodSystem.ext
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:56:56.677532+00:00
-- url     : https://prove2.me/submissions/ec9fc2e8-844b-4e5f-9a7d-22aecbb81873

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem
namespace Scott1980.Neighborhood.Subsystem
namespace _root_.Scott1980.Neighborhood.NeighborhoodSystem
theorem _root_.solution {D E : NeighborhoodSystem α}
    (hmem : ∀ X, D.mem X ↔ E.mem X) (hmaster : D.master = E.master) : D = E := by
  rcases D with ⟨Dmem, Dmaster, _, _, _⟩
  rcases E with ⟨Emem, Emaster, _, _, _⟩
  have hm : Dmem = Emem := funext fun X => propext (hmem X)
  subst hm
  subst hmaster
  rfl
end _root_.Scott1980.Neighborhood.NeighborhoodSystem
end Scott1980.Neighborhood.Subsystem
