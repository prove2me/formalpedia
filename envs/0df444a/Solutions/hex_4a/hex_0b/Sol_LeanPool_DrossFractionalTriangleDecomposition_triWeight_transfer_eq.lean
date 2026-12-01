-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triWeight_transfer_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:26:41.297305+00:00
-- url     : https://prove2.me/submissions/ad1e7011-7e4f-49bf-827b-593acc2b995c

module
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Mathlib.Tactic.Ring
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Theorems.hex_07.hex_79.Thm_LeanPool_DrossFractionalTriangleDecomposition_edgeNode_flow_sum
public import Theorems.hex_8f.hex_fa.Thm_LeanPool_DrossFractionalTriangleDecomposition_hkey_cancel
public import Theorems.hex_98.hex_32.Thm_LeanPool_DrossFractionalTriangleDecomposition_hkey_double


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
    (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
      (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
        (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
          F.f (Ghat.edge e'') (Ghat.edge e') else 0)) else 0) =
      2 * ((triThrough G e : ℝ) * wΔ - 1) := by
  have hkey :
      (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
        (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
          (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
            F.f (Ghat.edge e'') (Ghat.edge e') else 0)) else 0) =
      2 * ∑ e' : Sym2 V, F.f (Ghat.edge e) (Ghat.edge e') := by
    have hsplit :
        (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
          (∑ e'' ∈ triEdges t, ∑ e' : Sym2 V,
            (if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
              F.f (Ghat.edge e'') (Ghat.edge e') else 0)) else 0) =
        (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
          (∑ e' : Sym2 V, if K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e then
            F.f (Ghat.edge e) (Ghat.edge e') else 0) else 0) +
        (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then
          (∑ e'' ∈ (triEdges t).erase e, ∑ e' : Sym2 V,
            if K4pair G e'' e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e'' then
              F.f (Ghat.edge e'') (Ghat.edge e') else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      by_cases het : e ∈ triEdges t
      · rw [if_pos het, if_pos het, if_pos het,
          ← Finset.add_sum_erase (triEdges t) _ het]
      · rw [if_neg het, if_neg het, if_neg het, add_zero]
    rw [hsplit, hkey_double G wΔ F e, hkey_cancel G wΔ F e, add_zero]
  rw [hkey, edgeNode_flow_sum G wΔ hbal F hF he]
end LeanPool.DrossFractionalTriangleDecomposition
