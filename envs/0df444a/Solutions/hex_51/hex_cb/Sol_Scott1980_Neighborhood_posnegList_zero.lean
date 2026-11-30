-- Prove2me | solution 1 for Scott1980.Neighborhood.posnegList_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:54:34.034123+00:00
-- url     : https://prove2.me/submissions/b75b4b0f-9c4b-42e0-85b9-1a80edbb8e45

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
namespace Scott1980.Neighborhood
theorem _root_.solution (δ : ℕ → Bool) : posnegList δ 0 = ([], []) := rfl
end Scott1980.Neighborhood
