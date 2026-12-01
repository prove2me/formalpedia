-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.hkey_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:25:38.638155+00:00
-- url     : https://prove2.me/submissions/9f8edc7f-d3b8-4a80-be11-d05d5f340312

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
public import Theorems.hex_45.hex_da.Thm_LeanPool_DrossFractionalTriangleDecomposition_two_apex_count
public import Theorems.hex_c0.hex_be.Thm_LeanPool_DrossFractionalTriangleDecomposition_flow_zero_off_k4pair
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e' : Sym2 V, if K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
        F.f (Ghat.edge e) (Ghat.edge e') else 0) else 0) =
      2 * ∑ e' : Sym2 V, F.f (Ghat.edge e) (Ghat.edge e') := by
  have hswap :
      (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
        (∑ e' : Sym2 V, if K4pair G e e' ∧
          ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
            F.f (Ghat.edge e) (Ghat.edge e') else 0) else 0) =
      ∑ e' : Sym2 V, ∑ t ∈ G.cliqueFinset 3,
        if K4pair G e e' ∧ e ∈ triEdges t ∧
          ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
            F.f (Ghat.edge e) (Ghat.edge e') else 0 := by
    calc
      _ = ∑ t ∈ G.cliqueFinset 3, ∑ e' : Sym2 V,
          if K4pair G e e' ∧ e ∈ triEdges t ∧
            ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
              F.f (Ghat.edge e) (Ghat.edge e') else 0 := by
            apply Finset.sum_congr rfl
            intro t _
            by_cases het : e ∈ triEdges t <;> simp [het]
      _ = _ := by rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e' _
  by_cases hk : K4pair G e e'
  · have hc := two_apex_count G e e'
    rw [if_pos hk] at hc
    rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]
    norm_num
  · have hf := flow_zero_off_k4pair G wΔ F e e' hk
    simp [hk, hf]
end LeanPool.DrossFractionalTriangleDecomposition
