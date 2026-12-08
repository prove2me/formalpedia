-- Prove2me | solution 3 for QEC.Coding.BDL26LogicalQubitPreservation.stepRepresentative_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:50:04.378582+00:00
-- url     : https://prove2.me/submissions/f936a3e4-8b74-44b8-bd0a-fcf5c47eaf23

import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_37.hex_42.Def_QEC_Coding_FiniteAlternatingConstruction_LogicalQubitPreservation
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalQubitPreservation
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RZMap1CoordinateBridge MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (w : DualRepresentative S n) :
    (stepRepresentative S n w).1 = BDL26AlternatingCochain.stepMap1 S n w.1 := by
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
  | (try unfold stepRepresentative; try unfold BDL26AlternatingCochain.stepMap1; first | rfl | ring | abel | norm_num | simp_all | grind)
