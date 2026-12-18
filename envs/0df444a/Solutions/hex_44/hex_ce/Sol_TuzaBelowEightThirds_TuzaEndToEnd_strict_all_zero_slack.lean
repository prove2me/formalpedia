-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.strict_all_zero_slack
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:29.884031+00:00
-- url     : https://prove2.me/submissions/27492e31-f6ee-4fc6-8607-431501b001fb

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

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section TrianglesAndPackings

variable {V : Type*} [DecidableEq V]


end TrianglesAndPackings

section Invariants

variable {V : Type*} [Fintype V] [DecidableEq V]


end Invariants

section ClusterDecomposition

variable {V : Type*} [DecidableEq V]


variable [Fintype V]


end ClusterDecomposition


section LexOptimal

variable {V : Type*} [DecidableEq V]


end LexOptimal


section IndependentDomains

variable {V : Type*} [DecidableEq V]


end IndependentDomains


section ColoringCalculus


theorem sum_firedCount_eq_sum_ruleCount {V : Type*} [Fintype V] [DecidableEq V]
    (rules : List (ColorRule V)) :
    (∑ c : V → Bool, firedCount rules c) = (rules.map ruleCount).sum := by
  induction rules with
  | nil =>
    simp [firedCount]
  | cons r rs ih =>
    have hstep : ∀ c : V → Bool,
        firedCount (r :: rs) c = (if r.fires c = true then 1 else 0) + firedCount rs c := by
      intro c
      simp only [firedCount, List.filter_cons]
      cases hr : r.fires c <;> simp [Nat.add_comm]
    simp_rw [hstep, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    congr 1
    simp [ruleCount, Finset.sum_boole]


/-- Strict all-zero coloring slack (count form): if `firedCount` strictly
exceeds `tau G` on the all-false coloring, then `8 * tau G + 1 <= W`. -/
theorem strict_all_zero_slack_count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rules : List (ColorRule V)) (W : ℕ)
    (hcov : ∀ c : V → Bool, IsTriangleCover G (firedEdges rules c))
    (hstrict0 : tau G < firedCount rules (fun _ => false))
    (hW : 8 * (rules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V) :
    8 * tau G + 1 ≤ W := by
  have hlt : ∑ _c : V → Bool, tau G < ∑ c : V → Bool, firedCount rules c :=
    Finset.sum_lt_sum
      (fun c _ => (tau_le_card (hcov c)).trans (card_firedEdges_le_firedCount rules c))
      ⟨fun _ => false, Finset.mem_univ _, hstrict0⟩
  rw [Finset.sum_const, Finset.card_univ, card_colorings, smul_eq_mul, mul_comm,
    sum_firedCount_eq_sum_ruleCount] at hlt
  have hmul : 8 * tau G * 2 ^ Fintype.card V < W * 2 ^ Fintype.card V := by
    calc
      8 * tau G * 2 ^ Fintype.card V = 8 * (tau G * 2 ^ Fintype.card V) := by ring
      _ < 8 * (rules.map ruleCount).sum := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ ≤ W * 2 ^ Fintype.card V := hW
  have h8lt : 8 * tau G < W := Nat.lt_of_mul_lt_mul_right hmul
  omega


end ColoringCalculus


section KonigBipartite

variable {α β : Type*}


end KonigBipartite

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rules : List (ColorRule V)) (W : ℕ)
    (hcov : ∀ c : V → Bool, IsTriangleCover G (firedEdges rules c))
    (hstrict0 : tau G < (firedEdges rules (fun _ => false)).card)
    (hW : 8 * (rules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V) :
    8 * tau G + 1 ≤ W :=
  strict_all_zero_slack_count G rules W hcov
    (lt_of_lt_of_le hstrict0 (card_firedEdges_le_firedCount rules _)) hW
