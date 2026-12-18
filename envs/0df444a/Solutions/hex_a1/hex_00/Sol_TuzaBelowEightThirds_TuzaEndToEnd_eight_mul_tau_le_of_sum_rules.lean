-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.eight_mul_tau_le_of_sum_rules
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:01:05.433842+00:00
-- url     : https://prove2.me/submissions/24f715aa-9f92-4fb9-b56b-e87318daa5ce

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


/-- Exact finite averaging inequality over all `2^|V|` two-colorings: if `rules`
produces a triangle cover of `G` under every coloring, then
`tau G * 2^|V| <= sum_r ruleCount r`. -/
theorem tau_mul_pow_le_sum_rules {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (rules : List (ColorRule V))
    (hcov : ∀ c : V → Bool, IsTriangleCover G (firedEdges rules c)) :
    tau G * 2 ^ Fintype.card V ≤ (rules.map ruleCount).sum := by
  rw [← sum_firedCount_eq_sum_ruleCount]
  have hconst : tau G * 2 ^ Fintype.card V = ∑ _c : V → Bool, tau G := by
    rw [Finset.sum_const, Finset.card_univ, card_colorings, smul_eq_mul, mul_comm]
  rw [hconst]
  exact Finset.sum_le_sum (fun c _ => (tau_le_card (hcov c)).trans (card_firedEdges_le_firedCount rules c))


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
    (hW : 8 * (rules.map ruleCount).sum ≤ W * 2 ^ Fintype.card V) :
    8 * tau G ≤ W := by
  have h1 := tau_mul_pow_le_sum_rules G rules hcov
  have h2 : 8 * tau G * 2 ^ Fintype.card V ≤ W * 2 ^ Fintype.card V := by
    calc
      8 * tau G * 2 ^ Fintype.card V = 8 * (tau G * 2 ^ Fintype.card V) := by ring
      _ ≤ 8 * (rules.map ruleCount).sum := Nat.mul_le_mul_left 8 h1
      _ ≤ W * 2 ^ Fintype.card V := hW
  exact Nat.le_of_mul_le_mul_right h2 (Nat.pow_pos (by omega : 0 < 2))
