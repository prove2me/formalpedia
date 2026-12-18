-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.checkSources_subset_singleSources
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:02:50.317417+00:00
-- url     : https://prove2.me/submissions/c50a29af-63ea-4ede-9244-7d3ca56e4479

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
import Theorems.hex_9c.hex_33.Thm_TuzaBelowEightThirds_TuzaEndToEnd_IsCheckTri_card_checkSources_bounds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {J : Finset V} (hJ : IsCheckTri lt J) :
    checkSources lt J ⊆ singleSources lt := by
  have ⟨hge1, hle2⟩ := hJ.card_checkSources_bounds
  by_cases h1 : (checkSources lt J).card = 1
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp h1
    have hq_single := (one_gate_private_exists hJ hq_eq).1
    intro r hr
    rw [hq_eq, Finset.mem_singleton] at hr
    exact hr ▸ hq_single
  · have h2 : (checkSources lt J).card = 2 := by omega
    obtain ⟨q₁, q₂, _, _, _, _, _, _, _, hcs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hq1_s, hq2_s, _⟩ := two_gate_contact hJ h2
    intro r hr
    rw [hcs, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> assumption
