-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.regional_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:43:26.033478+00:00
-- url     : https://prove2.me/submissions/2c1df9d0-d98d-46ba-9d93-426cc717729b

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
import Theorems.hex_88.hex_36.Thm_TuzaBelowEightThirds_TuzaEndToEnd_regional_bound_of_max

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {O A Qs : Finset (Finset V)}
    (hO : IsTrianglePacking G O) (hO_card : O.card = nu G)
    (hA : IsTrianglePacking G A) (hAb : ∀ T ∈ A, blueCount O T = 1)
    (hQ : IsTrianglePacking (G.deleteEdges (packEdges A : Set (Sym2 V))) Qs)
    (hQr : ∀ q ∈ Qs, redCount O q = 1) :
    tau G + A.card + (touchedPairedRoots O A Qs).card ≤ 3 * O.card :=
  regional_bound_of_max hO (fun _ hO' => hO_card ▸ card_le_nu hO') hA hAb hQ hQr
