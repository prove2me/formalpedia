-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise419.peano_cons_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:49.433859+00:00
-- url     : https://prove2.me/submissions/19845852-4770-4e1f-82cd-d34286fb3a26

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
namespace Scott1980.Neighborhood.Exercise419
theorem _root_.solution {b : Bool} {σ τ : Str} (h : b :: σ = b :: τ) : σ = τ :=
  (List.cons.injEq b σ b τ).mp h |>.2
end Scott1980.Neighborhood.Exercise419
