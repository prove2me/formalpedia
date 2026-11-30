-- Prove2me | solution 1 for Scott1980.Neighborhood.Counterexample712C.powerDomain_hasTop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:58:37.274132+00:00
-- url     : https://prove2.me/submissions/812da1b7-8c6e-4228-ae43-cc05ac9ab882

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
import Theorems.hex_2c.hex_64.Thm_Scott1980_Neighborhood_Counterexample712C_hasTop_of_inter_closed

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}
namespace Scott1980.Neighborhood.Counterexample712C
theorem _root_.solution (V : NeighborhoodSystem γ) : HasTop V.PowerDomain :=
  hasTop_of_inter_closed V.PowerDomain (fun hX hY => V.PDmem_inter hX hY)
end Scott1980.Neighborhood.Counterexample712C
