-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.ruleCount_private_hinge
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:05:42.309723+00:00
-- url     : https://prove2.me/submissions/b3b3cd59-854b-44c0-832f-dcfd222e3262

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
import Theorems.hex_34.hex_80.Thm_TuzaBelowEightThirds_TuzaEndToEnd_pow_mul_card_filter_local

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


/-- Exact weight 3 for the private-source hinge rule (`z, x, a, b` pairwise distinct):
`8 * |{c | c z = c x ∧ (c a ≠ c z ∨ c b ≠ c z)}| = 3 * 2^|V|`. -/
theorem private_hinge_weight {V : Type*} [Fintype V] [DecidableEq V]
    {z x a b : V}
    (hzx : z ≠ x) (hza : z ≠ a) (hzb : z ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    8 * (Finset.univ.filter (fun c : V → Bool =>
      c z = c x ∧ (c a ≠ c z ∨ c b ≠ c z))).card = 3 * 2 ^ Fintype.card V := by
  have h := pow_mul_card_filter_local (emb4 hzx hza hzb hxa hxb hab)
    (fun g : Fin 4 → Bool => g 0 = g 1 ∧ (g 2 ≠ g 0 ∨ g 3 ≠ g 0))
  have hcount : (Finset.univ.filter
      (fun g : Fin 4 → Bool => g 0 = g 1 ∧ (g 2 ≠ g 0 ∨ g 3 ≠ g 0))).card = 6 := by decide
  rw [hcount] at h
  change 2 ^ 4 * (Finset.univ.filter (fun c : V → Bool =>
    c z = c x ∧ (c a ≠ c z ∨ c b ≠ c z))).card = 6 * 2 ^ Fintype.card V at h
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
    (e : Sym2 V) {z x a b : V}
    (hzx : z ≠ x) (hza : z ≠ a) (hzb : z ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hab : a ≠ b) :
    8 * ruleCount ⟨e, fun c => (!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))⟩ =
      3 * 2 ^ Fintype.card V := by
  have hfilt : Finset.univ.filter
      (fun c : V → Bool =>
        ((!isCross c s(z, x)) && (isCross c s(a, z) || isCross c s(b, z))) = true) =
      Finset.univ.filter (fun c : V → Bool => c z = c x ∧ (c a ≠ c z ∨ c b ≠ c z)) := by
    ext c; simp [isCross_mk]
  unfold ruleCount
  rw [hfilt]
  exact private_hinge_weight hzx hza hzb hxa hxb hab
