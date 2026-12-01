-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.srcCut_capacity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:29:20.210264+00:00
-- url     : https://prove2.me/submissions/c34b367e-c462-419d-b46c-680cfca365c1

module
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_cc.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_sum_Ghat
public import Theorems.hex_cf.hex_36.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_eq_zero_of_notMem
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ) :
    (⟨{Ghat.src}, by simp [drossNet], by simp [drossNet]⟩ :
      Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)).capacity = demand G wΔ := by
  change ∑ u ∈ {Ghat.src}, ∑ v ∈ Finset.univ \ {Ghat.src}, dcap G wΔ u v = demand G wΔ
  rw [Finset.sum_singleton, Finset.sum_sdiff_eq_sub (by simp), Finset.sum_singleton]
  have hss : dcap G wΔ Ghat.src Ghat.src = 0 := rfl
  rw [hss, sub_zero, sum_Ghat (fun v => dcap G wΔ Ghat.src v)]
  simp only [hss, show dcap G wΔ Ghat.src Ghat.snk = 0 from rfl, zero_add,
    show ∀ e, dcap G wΔ Ghat.src (Ghat.edge e) =
      max ((triThrough G e : ℝ) * wΔ - 1) 0 from fun _ => rfl]
  rw [demand]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro e _ he
  rw [triThrough_eq_zero_of_notMem G he]
  simp
end LeanPool.DrossFractionalTriangleDecomposition
