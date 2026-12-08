-- Prove2me | solution 3 for QEC.Coding.BDL26LogicalQubitPreservation.logical_left_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:04.116542+00:00
-- url     : https://prove2.me/submissions/15a06a5d-ef7d-47d1-86c0-b9bd82abea91

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (v : LogicalQuotient S n) :
    (logicalEquiv S n).symm (logicalEquiv S n v) = v := by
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
  | (try unfold logicalEquiv; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
