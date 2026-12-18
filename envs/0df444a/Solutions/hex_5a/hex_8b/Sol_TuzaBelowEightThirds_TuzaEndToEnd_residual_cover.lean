-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.residual_cover
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:42:47.227652+00:00
-- url     : https://prove2.me/submissions/6ddd610b-056c-4b04-817e-ed084c84b0af

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Theorems.hex_73.hex_30.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_blueEdgesP_add_Q
import Theorems.hex_e4.hex_4e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isTriangleCover_E_res

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section SourceDecomposition

variable {V : Type*} [DecidableEq V]


end SourceDecomposition


section ReplacementAndCollisions

variable {V : Type*} [DecidableEq V]


end ReplacementAndCollisions


section ContactClassification

variable {V : Type*} [DecidableEq V]


end ContactClassification


section GreedyGrouping

variable {V : Type*} [DecidableEq V]


end GreedyGrouping


section PageCovers

variable {V : Type*} [DecidableEq V]


theorem card_E_res_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    (E_res lt).card + lt.Q.card ≤
      3 * (lt.A.card + lt.P.card) + (repeatedSources lt).card + (groupCenters lt).card := by
  have h1 : (E_res lt).card ≤
      (packEdges lt.A).card + (blueEdgesP lt).card + (repeatedBases lt).card +
        (groupCenters lt).card := by
    unfold E_res
    calc
      (packEdges lt.A ∪ blueEdgesP lt ∪ repeatedBases lt ∪ groupCenters lt).card
          ≤ (packEdges lt.A ∪ blueEdgesP lt ∪ repeatedBases lt).card + (groupCenters lt).card :=
        Finset.card_union_le _ _
      _ ≤ (packEdges lt.A ∪ blueEdgesP lt).card + (repeatedBases lt).card +
            (groupCenters lt).card := by
        have := Finset.card_union_le (packEdges lt.A ∪ blueEdgesP lt) (repeatedBases lt)
        omega
      _ ≤ (packEdges lt.A).card + (blueEdgesP lt).card + (repeatedBases lt).card +
            (groupCenters lt).card := by
        have := Finset.card_union_le (packEdges lt.A) (blueEdgesP lt)
        omega
  have hA := card_packEdges_of_packing lt.valid.A_pack
  have hP := card_blueEdgesP_add_Q lt
  have hR := card_repeatedBases_le lt
  omega


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + lt.Q.card ≤
      3 * (lt.A.card + lt.P.card) + (repeatedSources lt).card + (groupCenters lt).card := by
  have htau := tau_le_card (isTriangleCover_E_res lt)
  have hcard := card_E_res_le lt
  omega
