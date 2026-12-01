-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.balance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:52.867577+00:00
-- url     : https://prove2.me/submissions/032f1305-e33f-4235-a1d7-3d84550d956a

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_30.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_handshake

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] {wΔ : ℝ}
    (hT : 0 < (G.cliqueFinset 3).card)
    (hwΔ : wΔ = (G.edgeFinset.card : ℝ) / (3 * (G.cliqueFinset 3).card)) :
    ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0 := by
  have hsum : (∑ e ∈ G.edgeFinset, (triThrough G e : ℝ)) =
      3 * (G.cliqueFinset 3).card := by
    rw [← Nat.cast_sum, handshake]
    push_cast
    ring
  have h3T : (3 : ℝ) * (G.cliqueFinset 3).card ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, hsum, hwΔ,
    nsmul_eq_mul, mul_one]
  field_simp
  ring
end LeanPool.DrossFractionalTriangleDecomposition
