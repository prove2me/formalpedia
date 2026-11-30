-- Prove2me | solution 1 for OlevskiiGram.exists_constraint_not_annihilated_of_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:51:37.287079+00:00
-- url     : https://prove2.me/submissions/e30964eb-4bc4-4e72-b905-4c7881dba4c2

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
import Theorems.hex_3f.hex_ca.Thm_OlevskiiGram_realDot_self_eq_zero

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤)
    {h : n → ℝ} (hhne : h ≠ 0) :
    ∃ j : ι, realDot h (a j) ≠ 0 := by
  by_contra hnone
  have hall : ∀ j : ι, realDot h (a j) = 0 := by
    intro j
    by_contra hj
    exact hnone ⟨j, hj⟩
  let φ : (n → ℝ) →ₗ[ℝ] ℝ := realDotLinearFunctional h
  have hrange : Set.range a ⊆ φ.ker := by
    rintro v ⟨j, rfl⟩
    exact hall j
  have hspan_le : Submodule.span ℝ (Set.range a) ≤ φ.ker :=
    (Submodule.span_le).2 hrange
  have hhker : h ∈ φ.ker := by
    have htop_le : (⊤ : Submodule ℝ (n → ℝ)) ≤ φ.ker := by
      simpa [hspan] using hspan_le
    exact htop_le trivial
  have hself : realDot h h = 0 := by
    simpa [φ, realDotLinearFunctional] using hhker
  exact hhne (realDot_self_eq_zero.mp hself)
end OlevskiiGram
