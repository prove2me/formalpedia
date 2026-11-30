-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementEmbedding.actualFlatImage_raw_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T21:25:04.969201+00:00
-- url     : https://prove2.me/submissions/aa0bb222-b179-4dd8-aef3-c7af108b6108

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Theorems.hex_08.hex_7d.Thm_QEC_Coding_BDL26ReplacementEmbedding_rawPositiveFace_flat

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace QEC.Coding.BDL26ReplacementEmbedding
theorem _root_.solution (P : TannerSquarePresentation) (S : OddScale)
    (J : Vertex P → E) (f : P.Face) (c : RawPositiveCell S) :
    actualFlatImage P S J (f, .inl (rawPositiveCellEquiv S c)) =
      rxFaceImage P S J (rawPositiveFace P S f c) := by
  unfold actualFlatImage
  rw [← rawPositiveFace_flat, Equiv.symm_apply_apply]
end QEC.Coding.BDL26ReplacementEmbedding
