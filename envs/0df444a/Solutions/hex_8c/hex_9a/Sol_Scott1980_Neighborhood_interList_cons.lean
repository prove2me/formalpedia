-- Prove2me | solution 1 for Scott1980.Neighborhood.interList_cons
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:50.401142+00:00
-- url     : https://prove2.me/submissions/967b8f64-3902-46f8-bac9-70e2e304fb12

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution (base : Set β) (Y : Set β) (M : List (Set β)) :
    interList base (Y :: M) = Y ∩ interList base M := rfl
end Scott1980.Neighborhood
