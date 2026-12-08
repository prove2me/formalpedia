-- Prove2me | solution 2 for Scott1976.DataTypesAsLattices.theorem_7_2_i
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:32:34.48067+00:00
-- url     : https://prove2.me/submissions/cdcf35bb-a1a4-48f0-a017-b1dfc5c09ed6

import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Definitions.hex_d0.hex_2f.Def_Scott1976_DataTypesAsLattices_Functionality
set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
theorem solution (a x y : Pomega) :
    (Ea a).rel x y ↔ typed x a ∧ typed y a ∧ x = y := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
