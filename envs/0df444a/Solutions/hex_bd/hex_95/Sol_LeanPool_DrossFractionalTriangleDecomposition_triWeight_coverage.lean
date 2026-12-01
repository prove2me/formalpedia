-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triWeight_coverage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:16.392021+00:00
-- url     : https://prove2.me/submissions/aae46825-ea43-4ba6-814d-26e2386c902a

module
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Mathlib.Tactic.Ring
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Theorems.hex_4a.hex_0b.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_transfer_eq
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ))
    (hF : F.value = demand G wΔ) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then triWeight G wΔ F t else 0) = 1 := by
  have hrw :
      (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then triWeight G wΔ F t else 0) =
      ∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
        (wΔ - (1 / 2) * (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
          (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
            F.f (Ghat.edge e'') (Ghat.edge e') else 0))) else 0 := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [triWeight, if_pos ht]
  rw [hrw]
  have hsplit : ∀ t : Finset V,
      (if e ∈ triEdges t then
        (wΔ - (1 / 2) * (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
          (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
            F.f (Ghat.edge e'') (Ghat.edge e') else 0))) else 0) =
      (if e ∈ triEdges t then wΔ else 0) -
        (1 / 2) * (if e ∈ triEdges t then
          (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
            (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
              F.f (Ghat.edge e'') (Ghat.edge e') else 0)) else 0) := by
    intro t
    by_cases hc : e ∈ triEdges t <;> simp [hc]
  rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [triWeight_transfer_eq G wΔ hbal F hF e he]
  have hA : (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then wΔ else 0) =
      (triThrough G e : ℝ) * wΔ := by
    rw [← Finset.sum_filter, Finset.sum_const, triThrough, nsmul_eq_mul]
  rw [hA]
  ring
end LeanPool.DrossFractionalTriangleDecomposition
