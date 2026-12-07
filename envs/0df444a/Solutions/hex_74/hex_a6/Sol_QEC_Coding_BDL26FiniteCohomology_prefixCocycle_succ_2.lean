-- Prove2me | solution 2 for QEC.Coding.BDL26FiniteCohomology.prefixCocycle_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:06:42.412844+00:00
-- url     : https://prove2.me/submissions/e66000f0-e50d-4f10-acfe-4fe0df83ce5e

import Definitions.hex_cb.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_SeedCohomology
import Definitions.hex_47.hex_f4.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology
import Definitions.hex_d8.hex_a0.Def_QEC_Coding_FiniteAlternatingConstruction_RZCohomology
import Definitions.hex_1b.hex_f2.Def_QEC_Coding_FiniteAlternatingConstruction_FiniteCohomology
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26FiniteCohomology
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26AlternatingCochain
open BDL26ReplacementCochainMaps BDL26RZMap1CoordinateBridge
open BDL26IndexedDecoder MultiscaleDecoder
open scoped Classical
theorem solution (S : OddScale) (n : Nat) (w : Cocycle S 0) :
    prefixCocycle S (n+1) w = stepCocycle S n (prefixCocycle S n w) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
