-- Prove2me | solution 2 for QEC.Coding.BDL26RXCohomology.backward_forward
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:31:48.200484+00:00
-- url     : https://prove2.me/submissions/46e67f10-cd50-4972-9edb-d09a585ef91c

import Definitions.hex_21.hex_c9.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Geometry
import Definitions.hex_71.hex_99.Def_QEC_Coding_FiniteAlternatingConstruction_RXCohomology_Equivalence
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXCohomology
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementCochainMaps BDL26RXDecoderAdapter BDL26ReplacementSupport
open BDL26RZMap1CoordinateBridge
open MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation)
    (A : TannerSquareAdmissibleV4 P) (R : TannerSquareCellularRegular P)
    (S : OddScale) (v : H1 P) :
    (equiv P A R S).symm (equiv P A R S v) = v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
