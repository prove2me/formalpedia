-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.isFreePage_iff_exists_freeApex
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:07.073797+00:00
-- url     : https://prove2.me/submissions/d664e65c-eae1-47ba-b66d-c60ba3ff5181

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

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {lt : LexTriple G} {q F : Finset V} :
    IsFreePage lt q F ↔ ∃ x ∈ freeApices lt q, F = freePageOf lt.O q x := by
  constructor
  · intro hF
    have ⟨hqQ, hFH, hbase_sub, _⟩ := hF
    have hqcard : q.card = 3 := (lt.Q_pack_G.1 q hqQ).card_eq
    have hqred : redCount lt.O q = 1 := (mem_Q_iff.mp hqQ).2
    obtain ⟨a, b, _, _, _, _, _, _, hbase, _, hverts, _, _, _, _⟩ := source_destruct hqcard hqred
    have hab_F : s(a, b) ∈ triEdges F :=
      hbase_sub (by rw [hbase]; exact Finset.mem_singleton_self _)
    obtain ⟨x, _, _, _, hFeq, _⟩ := tri_destruct_of_mem_triEdges hFH.card_eq hab_F
    have hFeq' : F = freePageOf lt.O q x := by
      rw [hFeq, freePageOf_eq_triple hverts]
    exact ⟨x, mem_freeApices_iff.mpr (hFeq' ▸ hF), hFeq'⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_freeApices_iff.mp hx
