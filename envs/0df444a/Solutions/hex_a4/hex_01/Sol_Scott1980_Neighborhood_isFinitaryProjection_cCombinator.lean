-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_cCombinator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:16:35.116164+00:00
-- url     : https://prove2.me/submissions/5dcf06a9-f035-4fe4-9810-e2693ff46fcd

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_2a.hex_84.Def_Scott1980_Neighborhood_Exercise715
import Definitions.hex_c8.hex_81.Def_Scott1980_Neighborhood_Exercise825Pow
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
import Definitions.hex_5c.hex_f8.Def_Scott1980_Neighborhood_Exercise825Closing
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Theorems.hex_8c.hex_71.Thm_Scott1980_Neighborhood_isProjection_cCombinator
import Theorems.hex_2d.hex_33.Thm_Scott1980_Neighborhood_isFinitary_cCombinator

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood
theorem _root_.solution : IsFinitaryProjection cCombinator :=
  ⟨isProjection_cCombinator, isFinitary_cCombinator⟩
end Scott1980.Neighborhood
