-- Prove2me | solution 3 for QEC.Coding.BDL26LogicalQubitPreservation.cocycleEquiv_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:33:15.539305+00:00
-- url     : https://prove2.me/submissions/fe43bb09-0e7d-4df9-ab07-ba26cc371809

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (w : DualRepresentative S n) :
    (cocycleEquiv S n w).1 = w.1 := by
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
  | (try unfold cocycleEquiv; first | rfl | ring | abel | norm_num | simp_all | grind)
