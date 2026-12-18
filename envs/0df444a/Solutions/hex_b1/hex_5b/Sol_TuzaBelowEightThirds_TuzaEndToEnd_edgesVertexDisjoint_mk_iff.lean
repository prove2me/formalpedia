-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.edgesVertexDisjoint_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.225149+00:00
-- url     : https://prove2.me/submissions/976c4d6c-b9a7-4598-a085-8de76ffe9512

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
import Definitions.hex_c2.hex_d0.Def_TuzaBelowEightThirds_TuzaAppendixC

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]
omit [DecidableEq V]

theorem solution {a b c d : V} :
    EdgesVertexDisjoint s(a, b) s(c, d) ↔ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq; exact h a ⟨by simp, by simp [heq]⟩
    · intro heq; exact h a ⟨by simp, by simp [heq]⟩
    · intro heq; exact h b ⟨by simp, by simp [heq]⟩
    · intro heq; exact h b ⟨by simp, by simp [heq]⟩
  · rintro ⟨hac, had, hbc, hbd⟩ v ⟨hv1, hv2⟩
    rw [Sym2.mem_iff] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
