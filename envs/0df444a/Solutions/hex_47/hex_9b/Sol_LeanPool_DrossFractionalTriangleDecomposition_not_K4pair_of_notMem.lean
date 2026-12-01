-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.not_K4pair_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:48.007172+00:00
-- url     : https://prove2.me/submissions/b0972bc0-6c3f-48a2-8e7c-e8d5991afb61

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_c8.hex_12.Thm_LeanPool_DrossFractionalTriangleDecomposition_card4_pairwise
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V] {e : Sym2 V} (he : e ∉ G.edgeFinset) (e' : Sym2 V) :
    ¬ K4pair G e e' := by
  rintro ⟨a, b, c, d, hab, _, hcard, hclq⟩
  apply he
  have hne : a ≠ b := (card4_pairwise hcard).1
  have hadj : G.Adj a b := hclq.1 (by simp) (by simp) hne
  rw [hab, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact hadj
end LeanPool.DrossFractionalTriangleDecomposition
