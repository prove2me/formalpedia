-- Prove2me | solution 1 for Scott1980.Neighborhood.primrec_ratMinCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:11:34.374817+00:00
-- url     : https://prove2.me/submissions/8829a2fd-20e1-46c8-a634-fa45537c0a77

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Theorems.hex_b5.hex_d0.Thm_Scott1980_Neighborhood_primrec_ratLeCode
import Theorems.hex_9e.hex_37.Thm_Domain_Recursive_primrec_selectFn


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
namespace Scott1980.Neighborhood
theorem _root_.solution : Nat.Primrec ratMinCode :=
  primrec_selectFn primrec_ratLeCode Nat.Primrec.left Nat.Primrec.right
end Scott1980.Neighborhood
