-- Prove2me | solution 1 for BN.add_smul_e_sub_e_mem_stdSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:42:08.799376+00:00
-- url     : https://prove2.me/submissions/38667fe6-f561-4874-8542-4dcf0df06757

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
import Theorems.hex_8c.hex_71.Thm_BN_add_smul_e_sub_e_apply
import Theorems.hex_e5.hex_8c.Thm_BN_sum_e_sub_e
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {i j : V} (hne : i ≠ j)
    {y : V → ℝ} (hy : y ∈ stdSimplex ℝ V) {t : ℝ}
    (hti : 0 ≤ y i + t) (htj : 0 ≤ y j - t) :
    y + t • (e i - e j) ∈ stdSimplex ℝ V := by
  refine ⟨fun k => ?_, ?_⟩
  · rw [add_smul_e_sub_e_apply hne]
    split_ifs
    · exact hti
    · exact htj
    · exact hy.1 k
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hy.2, sum_e_sub_e, mul_zero, add_zero]
end BN
