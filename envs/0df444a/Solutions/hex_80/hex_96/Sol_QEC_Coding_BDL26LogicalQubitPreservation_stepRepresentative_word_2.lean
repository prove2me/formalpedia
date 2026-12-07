-- Prove2me | solution 2 for QEC.Coding.BDL26LogicalQubitPreservation.stepRepresentative_word
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:52.224487+00:00
-- url     : https://prove2.me/submissions/71199863-51c3-44ba-a256-4d85db005c5e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
