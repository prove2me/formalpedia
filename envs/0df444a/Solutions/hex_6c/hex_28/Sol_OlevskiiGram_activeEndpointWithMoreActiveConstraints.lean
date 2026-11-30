-- Prove2me | solution 1 for OlevskiiGram.activeEndpointWithMoreActiveConstraints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:10:31.832818+00:00
-- url     : https://prove2.me/submissions/6a6569a6-44f3-44cf-85af-75beda41cc09

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_30.hex_5c.Thm_OlevskiiGram_activeConstraintCount_lt_of_old_active_and_new
import Theorems.hex_40.hex_6f.Thm_OlevskiiGram_activeEndpointWithNewActiveConstraint

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    (x₀ : n → ℝ) :
    activeConstraintSpan a x₀ ≠ ⊤ →
    (h : n → ℝ) →
    h ≠ 0 →
    (∀ j, |realDot x₀ (a j)| = 1 → realDot h (a j) = 0) →
    (δ : ℝ) →
    0 < δ →
    (∀ t : ℝ, |t| ≤ δ → x₀ + t • h ∈ constraintPolytope a) →
    ∃ (xPlus xMinus : n → ℝ) (c d : ℝ),
      xPlus ∈ constraintPolytope a ∧
      xMinus ∈ constraintPolytope a ∧
      0 < c ∧
      0 < d ∧
      c + d = 1 ∧
      x₀ = c • xPlus + d • xMinus ∧
      activeConstraintCount a x₀ < activeConstraintCount a xPlus := by
  intro hproper h hhne hhortho δ hδpos hlocal
  rcases activeEndpointWithNewActiveConstraint a hspan x₀
      hproper h hhne hhortho δ hδpos hlocal with
    ⟨xPlus, xMinus, c, d, jNew, hxPlus, hxMinus, hc, hd, hcd, hcomb,
      hold, hjOldInactive, hjNewActive⟩
  exact ⟨xPlus, xMinus, c, d, hxPlus, hxMinus, hc, hd, hcd, hcomb,
    activeConstraintCount_lt_of_old_active_and_new a x₀ xPlus
      hold hjOldInactive hjNewActive⟩
end OlevskiiGram
