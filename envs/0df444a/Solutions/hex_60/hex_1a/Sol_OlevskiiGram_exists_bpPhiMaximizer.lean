-- Prove2me | solution 1 for OlevskiiGram.exists_bpPhiMaximizer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:00:29.074462+00:00
-- url     : https://prove2.me/submissions/cbe3fef4-6334-4097-a477-3e2f6e7ede4b

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_27.hex_d9.Thm_OlevskiiGram_exists_parseval_weightedSquareSum_maximizer
import Theorems.hex_09.hex_60.Thm_OlevskiiGram_bpPhiWeights_nonneg

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι]
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hmono : ∀ i : ℕ, i < m → s m ≤ s i) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
        weightedSquareSum (bpPhiWeights s m) y ≤
          weightedSquareSum (bpPhiWeights s m) w) ∧
      activeConstraintSpan u w = ⊤ ∧
      ((m + 1 : ℕ) : ℝ) ≤ realDot w w := by
  classical
  rcases exists_parseval_weightedSquareSum_maximizer u hparseval
      (bpPhiWeights s m) (bpPhiWeights_nonneg s m hmono) with
    ⟨w, hwpoly, hwmax, hwactive, hnorm⟩
  refine ⟨w, hwpoly, hwmax, hwactive, ?_⟩
  simpa using hnorm
end OlevskiiGram
