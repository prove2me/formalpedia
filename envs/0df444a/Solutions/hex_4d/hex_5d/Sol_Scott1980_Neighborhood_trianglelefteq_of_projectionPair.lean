-- Prove2me | solution 1 for Scott1980.Neighborhood.trianglelefteq_of_projectionPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:55:15.071637+00:00
-- url     : https://prove2.me/submissions/87665cb0-c950-40c2-9350-9e1f542807db

import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable (i : ApproximableMap D E) (j : ApproximableMap E D)
namespace Scott1980.Neighborhood
theorem _root_.solution (hji : j.comp i = idMap D)
    (hij : i.comp j ≤ idMap E) : D ⊴ E :=
  ⟨Dprime i j, Dprime_subsystem i j, ⟨dprimeEquiv i j hji hij⟩⟩
end Scott1980.Neighborhood
