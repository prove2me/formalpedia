-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalQubitPreservation.indexed_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:40:45.228366+00:00
-- url     : https://prove2.me/submissions/e1cd7d22-d33a-4034-b0b1-4b14cb99696b

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Theorems.hex_cb.hex_14.Thm_QEC_Coding_BDL26FiniteCohomology_indexed_left_inverse
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (depth : Nat) (i : LevelIndex depth)
    (w : ((indexedFamily S depth).complex i).pureXLogicalQuotient) :
    (indexedLogicalEquiv S depth i).symm (indexedLogicalEquiv S depth i w) = w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
