-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.page_cover
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:42:38.484522+00:00
-- url     : https://prove2.me/submissions/9eb29f5c-49c5-46fc-a77c-08a81d8ee4f3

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
import Definitions.hex_93.hex_80.Def_TuzaBelowEightThirds_TuzaAppendixB_part5
import Theorems.hex_38.hex_bb.Thm_TuzaBelowEightThirds_TuzaEndToEnd_card_E_page_le
import Theorems.hex_d5.hex_b2.Thm_TuzaBelowEightThirds_TuzaEndToEnd_isTriangleCover_E_page

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (lt : LexTriple G) :
    tau G + (Q_L lt).card + (repeatedSources lt).card + (Q_L_priv lt).card ≤
      3 * (lt.A.card + lt.P.card) + (H_L lt).card := by
  have htau := tau_le_card (isTriangleCover_E_page lt)
  have hcard := card_E_page_le lt
  omega
