-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalQubitPreservation.cocycleEquiv_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:04:00.033733+00:00
-- url     : https://prove2.me/submissions/09d7d979-793b-4d89-8106-32a65c0ab474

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
