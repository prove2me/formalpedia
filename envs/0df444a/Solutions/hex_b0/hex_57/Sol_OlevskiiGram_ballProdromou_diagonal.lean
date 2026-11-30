-- Prove2me | solution 1 for OlevskiiGram.ballProdromou_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:15:33.966403+00:00
-- url     : https://prove2.me/submissions/1541fafd-b04e-4bee-9504-baeb047d4a6e

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_98.hex_86.Thm_OlevskiiGram_exists_bpInductionWitness
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] (m : ℕ)
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hanti : ∀ {i k : ℕ}, i ≤ k → s k ≤ s i)
    (hs_last : s (m + 1) = 0) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∑ i : Fin (m + 1), s i) ≤
        ∑ i : Fin (m + 1), s i * w i ^ 2 := by
  rcases exists_bpInductionWitness m u hparseval s hanti with
    ⟨w, hwpoly, hineq⟩
  refine ⟨w, hwpoly, ?_⟩
  simpa [hs_last] using hineq
end OlevskiiGram
