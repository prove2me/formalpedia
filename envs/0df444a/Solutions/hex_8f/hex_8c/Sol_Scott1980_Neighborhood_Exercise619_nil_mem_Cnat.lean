-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise619.nil_mem_Cnat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:29:12.089984+00:00
-- url     : https://prove2.me/submissions/e5ca09ba-f81d-4124-b842-5badef0ffb26

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619
namespace Scott1980.Neighborhood.Exercise619
theorem _root_.solution : ([] : Str) ∈ Cnat.sys.master := Set.mem_insert_iff.mpr (Or.inr rfl)
end Scott1980.Neighborhood.Exercise619
