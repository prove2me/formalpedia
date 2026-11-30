-- Prove2me | solution 1 for BN.inner_adjMatrix_le_turanFactor_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:16:33.632129+00:00
-- url     : https://prove2.me/submissions/46851885-8924-4ea8-9bed-242f02f6c221

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Theorems.hex_a2.hex_40.Thm_BN_motzkinStraus
import Theorems.hex_4a.hex_ab.Thm_BN_inner_sum
import Theorems.hex_6c.hex_2a.Thm_BN_inner_vecMulVec
import Theorems.hex_51.hex_51.Thm_BN_inner_one_vecMulVec

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {C : Matrix V V ℝ}
    (hC : IsCompletelyPositive C) :
    inner (G.adjMatrix ℝ) C ≤
      turanFactor G * inner (of fun _ _ => (1 : ℝ)) C := by
  obtain ⟨q, p, hp, rfl⟩ := hC
  rw [inner_sum Finset.univ (G.adjMatrix ℝ) (fun a => vecMulVec (p a) (p a))]
  rw [inner_sum Finset.univ (of fun _ _ => (1 : ℝ)) (fun a => vecMulVec (p a) (p a))]
  have hA : ∀ a, inner (G.adjMatrix ℝ) (vecMulVec (p a) (p a)) =
      p a ⬝ᵥ G.adjMatrix ℝ *ᵥ p a := fun a => inner_vecMulVec _ _
  have hJ : ∀ a, inner (of fun _ _ => (1 : ℝ)) (vecMulVec (p a) (p a)) =
      (∑ i, p a i) ^ 2 := fun a => inner_one_vecMulVec _
  simp_rw [hA, hJ]
  have hle : ∀ a, p a ⬝ᵥ G.adjMatrix ℝ *ᵥ p a ≤
      turanFactor G * (∑ i, p a i) ^ 2 := fun a => motzkinStraus (hp a)
  calc
    ∑ a, p a ⬝ᵥ G.adjMatrix ℝ *ᵥ p a
      ≤ ∑ a, turanFactor G * (∑ i, p a i) ^ 2 := Finset.sum_le_sum fun a _ => hle a
    _ = turanFactor G * ∑ a, (∑ i, p a i) ^ 2 := by rw [← Finset.mul_sum]
end BN
