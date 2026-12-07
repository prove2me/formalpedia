-- Prove2me | solution 3 for Scott1980.Neighborhood.Exercise722.interEq_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:11:17.133483+00:00
-- url     : https://prove2.me/submissions/b26c03f3-58c5-47a4-ba00-a7a80affd5ec

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
theorem solution (a b k : SExpr) :
    denote a ∩ denote b = denote k ↔ denote (.cap a b) = denote k := by 
  first | exact Iff.rfl | rfl | simp
