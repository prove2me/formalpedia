-- Prove2me | solution 3 for QEC.Coding.BDL26LogicalQubitPreservation.indexed_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:24:16.097794+00:00
-- url     : https://prove2.me/submissions/27716c4a-e4f7-4d3d-8477-29cea362dda3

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold indexedLogicalEquiv; try unfold depth; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
