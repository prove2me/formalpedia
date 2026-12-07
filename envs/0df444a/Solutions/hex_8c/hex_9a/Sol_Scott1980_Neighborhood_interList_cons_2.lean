-- Prove2me | solution 2 for Scott1980.Neighborhood.interList_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:11.295424+00:00
-- url     : https://prove2.me/submissions/ad8388e4-dbc4-4910-9dd7-759d7a5a37cf

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
theorem solution (base : Set β) (Y : Set β) (M : List (Set β)) :
    interList base (Y :: M) = Y ∩ interList base M := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
