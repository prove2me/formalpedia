-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.xCorrectionEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.557003+00:00
-- url     : https://prove2.me/submissions/a640e125-bc9d-4b71-a2b3-fce057f5a481

import Mathlib
import Definitions.hex_87.hex_ae.Def_QEC_Coding_FiniteAlternatingConstruction_IndexedDecoder
import Definitions.hex_88.hex_69.Def_QEC_Coding_FiniteAlternatingConstruction_RXStagedRestriction
import Definitions.hex_f1.hex_63.Def_QEC_Coding_FiniteAlternatingConstruction_XLocalWeightCertificates
import Definitions.hex_f4.hex_3d.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Regions
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXDecoderAdapter
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26RXLocalReplacement
open BDL26ReplacementSupport BDL26DecodingGraph MultiscaleDecoder
open scoped Classical
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (x : P.X) (e : DoubleCylinderEdge P x S) :
    (xCorrectionEquiv P S x e).1 = Sum.inl ⟨x,e⟩ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold xCorrectionEquiv; try unfold Sum.inl; first | rfl | simp_all | ring | omega | grind | aesop)
