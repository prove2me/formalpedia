-- Prove2me | solution 1 for BN.sum_sq_le_card_mul_sum_sq_finset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:39:31.331129+00:00
-- url     : https://prove2.me/submissions/13bc6193-b83b-4a89-a15b-e2825230616d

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
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution {ι : Type*} (s : Finset ι) (y : ι → ℝ) :
    (∑ i ∈ s, y i) ^ 2 ≤ s.card * ∑ i ∈ s, y i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) s y fun _ => (1 : ℝ)
  simp only [mul_one, one_pow] at h
  have h1 : ∑ i ∈ s, (1 : ℝ) = s.card := by
    simp [Finset.sum_const, nsmul_eq_mul]
  simpa [h1, mul_comm] using h
end BN
