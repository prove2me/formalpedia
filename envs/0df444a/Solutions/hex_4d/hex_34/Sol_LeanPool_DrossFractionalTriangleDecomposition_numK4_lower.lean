-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.numK4_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:28:13.756118+00:00
-- url     : https://prove2.me/submissions/5334aa8f-bbbe-40a0-8c5f-586cd008d564

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
public import Theorems.hex_88.hex_57.Thm_LeanPool_DrossFractionalTriangleDecomposition_codeg_ge_of_dense
public import Theorems.hex_41.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4_lower_bound
public import Theorems.hex_70.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_edge


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) {u v : V} (huv : G.Adj u v) :
    (triThrough G (s(u, v)) : ℝ) * ((triThrough G (s(u, v)) : ℝ) - (Fintype.card V : ℝ) / 10)
      ≤ 2 * (numK4Through G u v : ℝ) := by
  set d := Fintype.card V - G.minDegree with hd
  have hddef : ∀ w, Fintype.card V - G.degree w ≤ d :=
    fun w => Nat.sub_le_sub_left (G.minDegree_le_degree w) _
  have hA6 := k4_lower_bound G (u := u) (v := v) d hddef
  have hcodeg := codeg_ge_of_dense G h u v
  have hmc : G.minDegree ≤ Fintype.card V :=
    le_trans (G.minDegree_le_degree u)
      (by rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_univ _)
  have hd_le : 10 * d ≤ Fintype.card V := by omega
  have hcd : d ≤ codeg G u v := by omega
  rw [triThrough_edge G huv]
  rw [← Nat.cast_le (α := ℝ)] at hA6
  push_cast [Nat.cast_sub hcd] at hA6
  have hd_real : (d : ℝ) ≤ (Fintype.card V : ℝ) / 10 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
    calc (d : ℝ) * 10 = ((10 * d : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (Fintype.card V : ℝ) := by exact_mod_cast hd_le
  have hnn : (0 : ℝ) ≤ (codeg G u v : ℝ) := by positivity
  nlinarith [hA6, mul_nonneg hnn (show (0 : ℝ) ≤ (Fintype.card V : ℝ) / 10 - d by linarith)]
end LeanPool.DrossFractionalTriangleDecomposition
