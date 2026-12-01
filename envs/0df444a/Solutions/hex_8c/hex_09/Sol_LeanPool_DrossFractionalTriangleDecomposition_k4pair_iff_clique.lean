-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4pair_iff_clique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:24:37.112161+00:00
-- url     : https://prove2.me/submissions/6c33d311-7bf7-4d39-a079-6f4ca026b4b6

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
theorem _root_.solution (G : SimpleGraph V) (u v c d : V) :
    K4pair G (s(u, v)) (s(c, d)) ↔ G.IsNClique 4 {u, v, c, d} := by
  constructor
  · rintro ⟨a, b, c', d', hab, hcd, hcard, hclq⟩
    have hset : ({a, b, c', d'} : Finset V) = {u, v, c, d} := by
      rw [Sym2.eq_iff] at hab hcd
      ext x
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] <;> tauto
    rwa [hset] at hclq
  · intro hclq
    exact ⟨u, v, c, d, rfl, rfl, hclq.card_eq, hclq⟩
end LeanPool.DrossFractionalTriangleDecomposition
