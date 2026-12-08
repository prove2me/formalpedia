-- Prove2me | solution 3 for QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rxDualFace_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:09:33.014105+00:00
-- url     : https://prove2.me/submissions/da0dadcd-2aeb-4e9e-9f61-aca591850073

import Definitions.hex_d5.hex_df.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Reindex
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Definitions.hex_a1.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RZDecoderAdapter
import Definitions.hex_3f.hex_77.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Coordinates
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement hiding Two
open BDL26RZLocalReplacement hiding Two
open BDL26RZMap1CoordinateBridge hiding Two
open BDL26RXDecoderAdapter
open MultiscaleDecoder (BDL26Field)
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (f : RZFace (transposePresentation P) S) :
    rxDualFace P S ((rxDualFace P S).symm f) = f := by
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
  | (try unfold rxDualFace; try unfold symm; first | rfl | ring | abel | norm_num | simp_all | grind)
