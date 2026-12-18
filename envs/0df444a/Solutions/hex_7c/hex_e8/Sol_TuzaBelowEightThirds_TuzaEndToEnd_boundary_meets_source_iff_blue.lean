-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.boundary_meets_source_iff_blue
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:04.186191+00:00
-- url     : https://prove2.me/submissions/f7226c04-eb71-46bb-81bb-1c200c55c7f4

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
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_70.hex_74.Def_TuzaBelowEightThirds_TuzaAppendixA_part2

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G) {T : Finset V}
    {g e rho : Sym2 V} (hET : triEdges T = {g, e, rho})
    (hg : g ∈ packEdges lt.A \ packEdges lt.O)
    (hrho : rho ∉ E_init G lt.O lt.A (Q lt.O lt.P))
    {q : Finset V} (hq : q ∈ Q lt.O lt.P) :
    ¬ Disjoint (triEdges T) (triEdges q) ↔ e ∈ triEdges q := by
  have hqH := lt.valid.P_pack.1 q (Q_subset _ _ hq)
  have hqA := (isNClique_deleteEdges_iff.mp hqH).2
  have hqEinit := triEdges_source_subset_E_init (G := G) (O := lt.O) (A := lt.A) hq
  constructor
  · intro hm
    rw [Finset.not_disjoint_iff] at hm
    obtain ⟨x, hxT, hxq⟩ := hm
    rw [hET, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · exact (Finset.disjoint_left.mp hqA hxq (Finset.mem_sdiff.mp hg).1).elim
    · exact hxq
    · exact (hrho (hqEinit hxq)).elim
  · intro heq hd
    exact Finset.disjoint_left.mp hd (by rw [hET]; simp) heq
