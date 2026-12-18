-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.LexTriple.each_paired_root_at_most_one_source
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:33.959486+00:00
-- url     : https://prove2.me/submissions/589a4b80-fd1e-4b7f-b3e4-7aba8633cc64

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
import Theorems.hex_63.hex_a2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_each_paired_root_at_most_one_source

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} (lt : LexTriple G)
    {R q₁ q₂ : Finset V} (hR : R ∈ pairedRoots lt.O lt.A)
    (hq₁ : q₁ ∈ Q lt.O lt.P) (hq₂ : q₂ ∈ Q lt.O lt.P)
    (hm1 : ¬ Disjoint (triEdges q₁) (triEdges R))
    (hm2 : ¬ Disjoint (triEdges q₂) (triEdges R)) :
    q₁ = q₂ :=
  TuzaEndToEnd.each_paired_root_at_most_one_source lt.valid.O_pack
    (fun _ h => lt.card_le_O_card h) lt.valid.A_pack lt.valid.A_one_blue
    (fun _ _ h1 h2 h3 h4 => lt.max_A_of_O h1 h2 h3 h4)
    (lt.valid.P_pack.subset (Q_subset lt.O lt.P))
    (fun _ hq => (mem_Q_iff.mp hq).2) hR hq₁ hq₂ hm1 hm2
