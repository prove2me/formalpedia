-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise713.InclStructure.axiom_ii
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:59:09.328154+00:00
-- url     : https://prove2.me/submissions/18def11c-d3c5-4ae5-8c5d-adc0eca00f72

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_ab.hex_1b.Def_Scott1980_Neighborhood_Exercise713

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise713
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise713.InclStructure
variable (I : InclStructure)
namespace Scott1980.Neighborhood.Exercise713.InclStructure
theorem _root_.solution {n m k : ℕ} (h1 : I.INCL n m) (h2 : I.INCL m k) : I.INCL n k := I.incl_trans h1 h2
end Scott1980.Neighborhood.Exercise713.InclStructure
