-- Prove2me | solution 1 for Scott1980.Neighborhood.isOpen_genPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:38.315134+00:00
-- url     : https://prove2.me/submissions/b097b8a6-da5d-473d-a97f-7e09ed77d418

import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Clopen
import Definitions.hex_c2.hex_c6.Def_Scott1980_Neighborhood_Exercise813c
import Theorems.hex_29.hex_ad.Thm_Scott1980_Neighborhood_isClopen_genPoint

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
namespace Scott1980.Neighborhood
theorem _root_.solution (i : ℕ) : IsOpen (genPoint i) := (isClopen_genPoint i).isOpen
end Scott1980.Neighborhood
