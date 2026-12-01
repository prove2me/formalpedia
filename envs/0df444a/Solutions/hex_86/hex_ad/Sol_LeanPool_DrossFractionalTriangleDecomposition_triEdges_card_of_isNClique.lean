-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triEdges_card_of_isNClique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:07.271091+00:00
-- url     : https://prove2.me/submissions/4564b024-2314-4296-9ae9-afd0ff23a049

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V)
    {t : Finset V} (ht : G.IsNClique 3 t) : (triEdges t).card = 3 := by
  rw [triEdges, Finset.sym2_eq_image, Sym2.filter_image_mk_not_isDiag,
    Sym2.card_image_offDiag]
  simp [SimpleGraph.IsNClique.card_eq ht]
end LeanPool.DrossFractionalTriangleDecomposition
