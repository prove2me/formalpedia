-- Prove2me | solution 2 for Scott1980.Neighborhood.isFinitary_of_isClosureOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:04:20.25448+00:00
-- url     : https://prove2.me/submissions/131bbe28-d4d1-483d-9f51-a96ca4482221

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_72.hex_ee.Def_Scott1980_Neighborhood_Exercise814

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E} (h : IsClosureOperator a)
namespace Scott1980.Neighborhood
theorem _root_.solution (h : IsClosureOperator a) : IsFinitary a :=
  ⟨CompactFix h, domainOfClosure h, ⟨fixSetOrderIso h⟩⟩
end Scott1980.Neighborhood
