-- Prove2me | solution 2 for Scott1980.Neighborhood.testBit_mod_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:03:37.263371+00:00
-- url     : https://prove2.me/submissions/5e5a5610-23ff-454b-af96-26ff575863b4

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
theorem solution (n k i : ℕ) :
    (n % 2 ^ k).testBit i = (decide (i < k) && n.testBit i) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
