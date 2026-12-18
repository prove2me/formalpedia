-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.card_blueEdgesP_add_Q
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.445201+00:00
-- url     : https://prove2.me/submissions/ca8e0345-cb0b-4f37-aa23-44c70356bfa7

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


theorem packEdges_P_sdiff_O_eq_allSelectedBases {G : SimpleGraph V} (lt : LexTriple G) :
    packEdges lt.P \ packEdges lt.O = allSelectedBases lt := by
  ext e
  simp only [Finset.mem_sdiff, mem_packEdges_iff, allSelectedBases, Finset.mem_biUnion,
    sourceBaseSet]
  constructor
  · rintro ⟨⟨T, hTP, heT⟩, heRed⟩
    have hTQ : T ∈ lt.Q := by
      by_contra hnotQ
      have hblue3 := lt.P_diff_Q_all_blue (Finset.mem_sdiff.mpr ⟨hTP, hnotQ⟩)
      have hsum := blueCount_add_redCount (O := lt.O) (lt.P_pack_G.1 T hTP).card_eq
      have hred0 : redCount lt.O T = 0 := by omega
      exact heRed (mem_packEdges_iff.mp (redCount_eq_zero_iff.mp hred0 heT))
    exact ⟨T, hTQ, heT, heRed⟩
  · rintro ⟨q, hqQ, heq, heRed⟩
    exact ⟨⟨q, lt.Q_subset_P hqQ, heq⟩, heRed⟩


end PageCovers

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G) :
    (blueEdgesP lt).card + lt.Q.card = 3 * lt.P.card := by
  unfold blueEdgesP
  rw [← card_allSelectedBases lt, ← packEdges_P_sdiff_O_eq_allSelectedBases lt,
    Finset.card_inter_add_card_sdiff, card_packEdges_of_packing lt.P_pack_G]
