-- Prove2me | solution 2 for QEC.Coding.BDL26RXDecoderAdapter.qSyndromeEquiv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:16.260158+00:00
-- url     : https://prove2.me/submissions/539da420-f267-42fe-8fd7-39ae766a4589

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
    (q : P.Q) (e : QDoubleCylinderEdge P q S) :
    (qSyndromeEquiv P S q e).1 = Sum.inl (Sum.inr ⟨q,e⟩) := by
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
  | (try unfold qSyndromeEquiv; try unfold Sum.inl; try unfold Sum.inr; first | rfl | simp_all | ring | omega | grind | aesop)
