-- Prove2me | solution 1 for OlevskiiGram.bpPhi_maximizer_comparison_dropLast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:43:29.178135+00:00
-- url     : https://prove2.me/submissions/f4377263-9c37-40c0-96dd-bb07d07aa6d8

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_e4.hex_ec.Thm_OlevskiiGram_extendByZero_mem_constraintPolytope

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] {m : ℕ}
    (u : ι → Fin (m + 1) → ℝ) (s : ℕ → ℝ)
    {wCur : Fin (m + 1) → ℝ} {wPrev : Fin m → ℝ}
    (hmax : ∀ y : Fin (m + 1) → ℝ, y ∈ constraintPolytope u →
      weightedSquareSum (bpPhiWeights s m) y ≤
        weightedSquareSum (bpPhiWeights s m) wCur)
    (hPrev : wPrev ∈ constraintPolytope (dropLastConstraints u)) :
    weightedSquareSum (bpPhiWeights s m) (extendByZero wPrev) ≤
      weightedSquareSum (bpPhiWeights s m) wCur :=
  hmax (extendByZero wPrev) (extendByZero_mem_constraintPolytope u hPrev)
end OlevskiiGram
