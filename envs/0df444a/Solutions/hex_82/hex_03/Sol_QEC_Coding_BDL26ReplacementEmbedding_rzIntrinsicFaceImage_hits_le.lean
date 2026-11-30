-- Prove2me | solution 1 for QEC.Coding.BDL26ReplacementEmbedding.rzIntrinsicFaceImage_hits_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:50:00.644191+00:00
-- url     : https://prove2.me/submissions/e537a19b-d806-46a5-a4cd-975cdcd614c1

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
import Theorems.hex_e2.hex_3d.Thm_QEC_Coding_BDL26ReplacementEmbedding_rzLocalSquareImage_hits_le
import Theorems.hex_05.hex_ea.Thm_QEC_Coding_BDL26ReplacementEmbedding_familyHits_group_card_le
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace QEC.Coding.BDL26ReplacementEmbedding
theorem _root_.solution (P : TannerSquarePresentation) (A : TannerSquareAdmissible P)
    (S : OddScale) (J : Vertex P → E) (z : P.Z) (region : Set E) :
    (familyHits (rzIntrinsicFaceImage P A S J z) region).card ≤
      (familyHits (rzFaceImage P A S J) region).card :=
  (familyHits_group_card_le (rzLocalSquareImage P A S J z) region).trans
    (rzLocalSquareImage_hits_le P A S J z region)
end QEC.Coding.BDL26ReplacementEmbedding
