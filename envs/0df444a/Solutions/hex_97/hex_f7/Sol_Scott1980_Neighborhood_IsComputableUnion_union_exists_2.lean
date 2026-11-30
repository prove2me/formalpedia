-- Prove2me | solution 2 for Scott1980.Neighborhood.IsComputableUnion.union_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:16:12.259515+00:00
-- url     : https://prove2.me/submissions/4e50845b-c902-4a1e-827e-1844cc5b7c2b

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
open Scott1980.Neighborhood.IsComputableUnion
variable {α : Type*} {V : NeighborhoodSystem α} {P : ComputablePresentation V}
namespace Scott1980.Neighborhood.IsComputableUnion
theorem _root_.solution (hunion : V.UnionClosed) (n m : ℕ) :
    ∃ k, P.X k = P.X n ∪ P.X m :=
  P.surj (hunion (P.mem_X n) (P.mem_X m))
end Scott1980.Neighborhood.IsComputableUnion
