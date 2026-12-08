-- Prove2me | solution 3 for QEC.Coding.BDL26RXDecoderAdapter.map2_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:24:41.86257+00:00
-- url     : https://prove2.me/submissions/676fb649-3d9b-4646-8e98-fbcd636182fb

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rxMap2Coord; try unfold zPairEquiv; try unfold val; first | rfl | omega | ring | norm_num | simp_all | grind)
