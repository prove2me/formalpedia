-- Prove2me | solution 3 for QEC.Coding.BDL26ReplacementEmbedding.rxFaceSlot_oldZ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:59:53.4876+00:00
-- url     : https://prove2.me/submissions/79f1f736-6799-47ef-a131-7af5225ce43c

import Definitions.hex_eb.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbedding
import Definitions.hex_d4.hex_c3.Def_QEC_Coding_FiniteAlternatingConstruction_QuantitativeBounds
import Definitions.hex_a2.hex_f0.Def_QEC_Coding_FiniteAlternatingConstruction_BoundedValenceSuccessors
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Module
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_c7.hex_80.Def_QEC_Coding_FiniteAlternatingConstruction_ReplacementEmbeddingCoordinates
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26ReplacementEmbedding
open scoped InnerProductSpace
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement BDL26QuantitativeBounds
theorem solution (P : TannerSquarePresentation) (S : OddScale) (f : P.Face)
    (copy : BDL26FiniteTannerSquare.Two) :
    rxFaceSlotEquiv P S (.inr (.inr (f, copy))) = (f, .inr (.inr copy)) := by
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
  | (try unfold rxFaceSlotEquiv; try unfold inr; try unfold copy; first | rfl | ring | abel | norm_num | simp_all | grind)
