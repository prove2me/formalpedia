-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.marked_packing_lemma_triMarks
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:29.350221+00:00
-- url     : https://prove2.me/submissions/524d690a-429f-434a-b4ac-8d04f3ffdce7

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC
import Theorems.hex_38.hex_99.Thm_TuzaBelowEightThirds_TuzaEndToEnd_marked_packing_lemma

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G₀ : SimpleGraph V) [DecidableRel G₀.Adj]
    (N M : Finset (Finset V))
    (hN : IsTrianglePacking G₀ N) (hM : IsTrianglePacking G₀ M)
    (hinter : ∀ σ ∈ M, (triEdges σ ∩ packEdges N).card = 1) :
    tau G₀ + 9 * N.card + M.card ≤ 12 * nu G₀ := by
  simpa [MarkedPacking.ofTriMarks] using
    marked_packing_lemma G₀ (MarkedPacking.ofTriMarks N M hN hM hinter)
