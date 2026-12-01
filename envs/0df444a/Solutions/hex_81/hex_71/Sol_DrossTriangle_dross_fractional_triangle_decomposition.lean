-- Prove2me | solution 1 for DrossTriangle.dross_fractional_triangle_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:34:58.283302+00:00
-- url     : https://prove2.me/submissions/e68303c1-ff14-4937-844f-ee1cbb4b4b48

module
public import Mathlib
public import Definitions.hex_9d.hex_80.Def_LeanPool_DrossFractionalTriangleDecomposition
public import Definitions.hex_e6.hex_45.Def_DrossTriangle_Solution
public import Theorems.hex_df.hex_64.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_fractional_flow_exact


set_option autoImplicit true
@[expose] public section
public section
open SimpleGraph Finset
open DrossTriangle
namespace DrossTriangle
theorem _root_.solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : 9 * Fintype.card V ≤ 10 * G.minDegree) :
    FractionalTriangleDecomp G := by
  obtain ⟨w, hw, he⟩ :=
    LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_exact G h
  exact ⟨w, hw, he⟩
end DrossTriangle
