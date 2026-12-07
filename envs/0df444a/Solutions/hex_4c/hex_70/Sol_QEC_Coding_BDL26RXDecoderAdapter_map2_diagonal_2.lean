-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.map2_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:38:17.366269+00:00
-- url     : https://prove2.me/submissions/8e2afd13-0d09-4bf6-bdfe-0eb80a278a94

import Definitions.hex_f4.hex_3d.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Regions
import Definitions.hex_19.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Sectors
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26ReplacementCochainMaps BDL26RXStagedRestriction
open BDL26DecodingGraph MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (w : Word BDL26Field P.Z) (z : P.Z) (c : Fin 2) :
    rxMap2Coord P S w (zPairEquiv P S (z,c)).val = w z := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
