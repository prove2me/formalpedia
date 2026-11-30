-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise724.embStr_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:07:18.637572+00:00
-- url     : https://prove2.me/submissions/8432f666-9873-4990-84f5-e9affb8ab9c1

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
import Theorems.hex_62.hex_77.Thm_Scott1980_Neighborhood_Exercise724_bitToNat_injective

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
namespace Scott1980.Neighborhood.Exercise724
theorem _root_.solution : Function.Injective embStr :=
  List.map_injective_iff.mpr bitToNat_injective
end Scott1980.Neighborhood.Exercise724
