-- Prove2me | solution 2 for Scott1980.Neighborhood.Example62A.A_domain_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:42:33.894127+00:00
-- url     : https://prove2.me/submissions/19c5d4f0-9808-40d7-98cc-a7c9b294b538

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_5e.hex_d1.Def_Scott1980_Neighborhood_Example62A

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62A
open NeighborhoodSystem ApproximableMap ExampleB
variable {β : Type*} {n : ℕ}
variable {n : ℕ}
namespace Scott1980.Neighborhood.Example62A
theorem _root_.solution (hn : 0 < n) : Asys n hn ≅ᴰ AAsys hn := ⟨aaEquiv hn⟩
end Scott1980.Neighborhood.Example62A
