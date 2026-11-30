-- Prove2me | solution 1 for Scott1980.Neighborhood.idEndofunctor_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:01:54.253553+00:00
-- url     : https://prove2.me/submissions/3a9721c0-3a66-4749-a1cb-b2dfcecea072

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
namespace Scott1980.Neighborhood
theorem _root_.solution {Obj : Type u} [Category Obj] {X Y : Obj}
    (f : Category.Hom X Y) : (idEndofunctor Obj).map f = f := rfl
end Scott1980.Neighborhood
