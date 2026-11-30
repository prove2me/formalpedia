-- Prove2me | solution 1 for Scott1980.Neighborhood.testBit_bitmaskOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:41:18.811163+00:00
-- url     : https://prove2.me/submissions/fbbb569d-e168-427c-9836-1855f467e7df

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Theorems.hex_36.hex_4c.Thm_Scott1980_Neighborhood_testBit_sum_two_pow

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
namespace Scott1980.Neighborhood
theorem _root_.solution {s : Finset ℕ} {i : ℕ} : (bitmaskOf s).testBit i ↔ i ∈ s :=
  testBit_sum_two_pow
end Scott1980.Neighborhood
