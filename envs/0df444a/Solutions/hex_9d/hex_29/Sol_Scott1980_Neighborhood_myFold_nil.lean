-- Prove2me | solution 1 for Scott1980.Neighborhood.myFold_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:00:15.471436+00:00
-- url     : https://prove2.me/submissions/2acfbbf9-c86f-467d-85f8-410cf7910a51

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
namespace Scott1980.Neighborhood
theorem _root_.solution : myFold P qChar cons [] = P.masterIdx := rfl
end Scott1980.Neighborhood
