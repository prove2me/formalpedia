-- Prove2me | solution 1 for OlevskiiGram.exists_parseval_polytope_point_norm_ge_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:35:45.425831+00:00
-- url     : https://prove2.me/submissions/c9e6d1db-b017-4905-b8c7-6f87c270a4d3

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_02.hex_82.Thm_OlevskiiGram_parsevalFrame_span_top
import Theorems.hex_cc.hex_88.Thm_OlevskiiGram_parsevalFrame_active_norm_lower
import Theorems.hex_2c.hex_5f.Thm_OlevskiiGram_activeConstraintMaximizer
import Theorems.hex_b7.hex_a2.Thm_OlevskiiGram_constraintPolytope_convex


set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (u : ι → n → ℝ)
    (hparseval : ∀ x : n → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i) :
    ∃ w : n → ℝ,
      (∀ j, |realDot w (u j)| ≤ 1) ∧
      (Fintype.card n : ℝ) ≤ realDot w w := by
  classical
  have hspan : Submodule.span ℝ (Set.range u) = ⊤ :=
    parsevalFrame_span_top u hparseval
  have hconv :
      ConvexOn ℝ (constraintPolytope u) (fun _ : n → ℝ => (0 : ℝ)) :=
    convexOn_const (0 : ℝ) (constraintPolytope_convex u)
  rcases activeConstraintMaximizer u (fun _ : n → ℝ => (0 : ℝ))
      hspan continuous_const hconv with
    ⟨w, hwpoly, _hwmax, hwactive⟩
  exact ⟨w, hwpoly, parsevalFrame_active_norm_lower u hparseval w hwactive⟩
end OlevskiiGram
