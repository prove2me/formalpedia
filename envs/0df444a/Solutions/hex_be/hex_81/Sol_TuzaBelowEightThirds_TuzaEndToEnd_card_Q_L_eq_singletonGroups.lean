-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.card_Q_L_eq_singletonGroups
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.377725+00:00
-- url     : https://prove2.me/submissions/4d9bd58b-1c94-4fb9-9467-d88c06c90388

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
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_0b.hex_44.Def_TuzaBelowEightThirds_TuzaAppendixB_part2
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) : (Q_L lt).card = (singletonGroups lt).length := by
  have hpw : (singletonGroups lt).Pairwise (fun g₁ g₂ => Disjoint g₁.sources g₂.sources) :=
    (greedyGroups_spec lt).pairwise_disjoint.filter _
  rw [Q_L, card_groupUnion_of_pairwise hpw]
  have hmap : (singletonGroups lt).map (fun g => g.sources.card) =
      (singletonGroups lt).map (fun _ => 1) := by
    apply List.map_congr_left
    intro g hg
    exact decide_eq_true_eq.mp (List.mem_filter.mp hg).2
  rw [hmap]
  induction (singletonGroups lt) with
  | nil => simp
  | cons _ _ ih => simp [Nat.add_comm]
