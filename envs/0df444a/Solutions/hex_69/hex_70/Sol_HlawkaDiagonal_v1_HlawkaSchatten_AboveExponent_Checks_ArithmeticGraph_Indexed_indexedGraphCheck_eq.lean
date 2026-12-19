-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed.indexedGraphCheck_eq
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T03:54:34.709822+00:00
-- url     : https://prove2.me/submissions/079c23f3-c07f-4553-bafa-4e5f95daa21f

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_b1.hex_75.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Intervals
import Definitions.hex_d0.hex_10.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_Powers
import Definitions.hex_ad.hex_d4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_VaryingPowerTrace
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Init.Data.Array.Lemmas

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
open HlawkaSchatten.BelowExponent.Vertex

open HlawkaSchatten.AboveExponent.Checks

open RationalInterval VaryingPowerTrace ArithmeticGraph

private theorem indexedReadOne_eq {α β : Type} (data : Array α) (i : ℕ) (f : α → β) :
    indexedReadOne data i f = readOne data.toList i f := by
  simp only [indexedReadOne, readOne, Array.getElem?_toList]

private theorem indexedReadTwo_eq {α β : Type} (data : Array α) (i j : ℕ) (f : α → α → β) :
    indexedReadTwo data i j f = readTwo data.toList i j f := by
  simp only [indexedReadTwo, readTwo, Array.getElem?_toList]

private theorem indexedPrimitiveBounds_eq (I B : Array RatBounds) (op : Operation) (candidate : RatBounds) :
    indexedPrimitiveBounds I B op candidate = primitiveBounds I.toList B.toList op candidate := by
  cases op <;> simp only [indexedPrimitiveBounds, primitiveBounds,
    indexedReadOne_eq, indexedReadTwo_eq, Array.getElem?_toList]

private theorem indexedNodeCheck_eq (I B : Array RatBounds) (node : Node) :
    indexedNodeCheck I B node = nodeCheck I.toList B.toList node := by
  simp only [indexedNodeCheck, nodeCheck, indexedPrimitiveBounds_eq, Array.length_toList]
  rfl

private theorem indexedCheckFrom_eq (I B : Array RatBounds) (nodes : List Node) :
    indexedCheckFrom I B nodes = checkFrom I.toList B.toList nodes := by
  induction nodes generalizing B with
  | nil => rfl
  | cons node ns ih =>
      simp only [indexedCheckFrom, checkFrom, indexedNodeCheck_eq, ih, Array.toList_push]

private theorem indexedCheckGuard_eq (B : Array RatBounds) (g : NamedGuard) :
    indexedCheckGuard B g = checkGuard B.toList g := by
  simp only [indexedCheckGuard, checkGuard, Array.getElem?_toList]
  rfl
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph

theorem solution (I : Array RatBounds) (nodes : List Node) (guards : List NamedGuard) :
    indexedGraphCheck I nodes guards = graphCheck I.toList nodes guards := by
  have hg : indexedCheckGuard (nodes.toArray.map Node.bounds) =
      checkGuard (nodes.map Node.bounds) := by
    funext g
    simpa only [Array.toList_map, List.toList_toArray] using
      indexedCheckGuard_eq (nodes.toArray.map Node.bounds) g
  rw [indexedGraphCheck, graphCheck, indexedCheckFrom_eq, hg]
  simp only [Array.all_toList]
