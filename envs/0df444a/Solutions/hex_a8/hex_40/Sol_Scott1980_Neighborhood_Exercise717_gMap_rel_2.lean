-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise717.gMap_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:27:54.063585+00:00
-- url     : https://prove2.me/submissions/49c7cd15-d6a9-4feb-9a74-4cb5ec893f9d

import Definitions.hex_8b.hex_48.Def_Scott1980_Neighborhood_Exercise717
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Example61 Exercise510 Proposition77
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
open Scott1980.Neighborhood.Exercise717
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}
theorem solution {hD : ∀ X, D.mem X → X.Nonempty} {W : Set (List Bool × α)} {Z : Set β} :
    (gMap u v hD).rel W Z ↔ GRel u v W Z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
