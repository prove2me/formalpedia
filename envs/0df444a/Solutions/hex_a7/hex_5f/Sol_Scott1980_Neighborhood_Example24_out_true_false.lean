-- Prove2me | solution 1 for Scott1980.Neighborhood.Example24.out_true_false
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:27:47.784519+00:00
-- url     : https://prove2.me/submissions/10f413b3-37bf-46e0-b100-29658d4256f2

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
namespace Scott1980.Neighborhood.Example24
theorem _root_.solution (t : Str) : out (true :: false :: t) = false :: t := rfl
end Scott1980.Neighborhood.Example24
