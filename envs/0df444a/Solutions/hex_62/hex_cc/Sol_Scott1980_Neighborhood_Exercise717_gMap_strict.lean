-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise717.gMap_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:28.482434+00:00
-- url     : https://prove2.me/submissions/3e63c14b-107f-47eb-af75-f2f6d51ced64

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
namespace Scott1980.Neighborhood.Exercise717
theorem _root_.solution (hD : ∀ X, D.mem X → X.Nonempty) :
    IsStrict (gMap u v hD) := fun _ h => gRel_gamma_inv hD h
end Scott1980.Neighborhood.Exercise717
