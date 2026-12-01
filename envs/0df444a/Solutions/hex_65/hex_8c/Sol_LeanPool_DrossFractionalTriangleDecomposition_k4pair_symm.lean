-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4pair_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:26.84216+00:00
-- url     : https://prove2.me/submissions/20afa5ed-52f0-4c6e-8f75-2e0e042dc6d4

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) (e₁ e₂ : Sym2 V) :
    K4pair G e₁ e₂ ↔ K4pair G e₂ e₁ := by
  have hone : ∀ f₁ f₂ : Sym2 V, K4pair G f₁ f₂ → K4pair G f₂ f₁ := by
    rintro f₁ f₂ ⟨a, b, c, d, h1, h2, hcard, hclq⟩
    have hset : ({c, d, a, b} : Finset V) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    exact ⟨c, d, a, b, h2, h1, by rw [hset]; exact hcard, by rw [hset]; exact hclq⟩
  exact ⟨hone e₁ e₂, hone e₂ e₁⟩
end LeanPool.DrossFractionalTriangleDecomposition
