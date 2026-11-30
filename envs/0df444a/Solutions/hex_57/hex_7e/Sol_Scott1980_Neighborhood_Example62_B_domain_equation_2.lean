-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62.B_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:18.498139+00:00
-- url     : https://prove2.me/submissions/6c33513d-dfe1-4612-babc-4110523ae9da

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB
open Scott1980.Neighborhood.Example62
namespace Scott1980.Neighborhood.Example62
theorem _root_.solution : B ≅ᴰ sum B B B_nonempty B_nonempty :=
  ⟨bbEquiv⟩
end Scott1980.Neighborhood.Example62
