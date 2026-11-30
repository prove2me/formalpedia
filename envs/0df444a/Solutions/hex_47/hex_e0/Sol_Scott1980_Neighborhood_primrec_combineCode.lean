-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_combineCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:56.810233+00:00
-- url     : https://prove2.me/submissions/d6a05387-9c2d-4b22-9b63-ddef5bf9d665

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Theorems.hex_78.hex_a1.Thm_Scott1980_Neighborhood_primrec_qpCombineBop
import Theorems.hex_99.hex_17.Thm_Domain_Recursive_primrec_crossCombine


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec (fun t => combineCode t.unpair.1 t.unpair.2) :=
  primrec_crossCombine primrec_qpCombineBop
end Scott1980.Neighborhood
