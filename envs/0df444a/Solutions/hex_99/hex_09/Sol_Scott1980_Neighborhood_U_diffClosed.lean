-- Prove2me | solution 1 for Scott1980.Neighborhood.U_diffClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:45:12.498005+00:00
-- url     : https://prove2.me/submissions/b2dd711e-6450-4fb5-9dd9-d04a08fb7d22

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Theorems.hex_e2.hex_e9.Thm_Scott1980_Neighborhood_U_diff_mem

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution : U.DiffClosed := fun hX hY => U_diff_mem hX hY
end Scott1980.Neighborhood
