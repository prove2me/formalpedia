-- Prove2me | solution 1 for OlevskiiGram.constraintPolytope_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:54:49.637726+00:00
-- url     : https://prove2.me/submissions/b22052c9-bc5e-416f-b05c-fa9c7a00355e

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
import Theorems.hex_f5.hex_08.Thm_OlevskiiGram_constraintLinearMap_injective_of_span

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n ι : Type*} [Fintype n] [Fintype ι]
    (a : ι → n → ℝ)
    (hspan : Submodule.span ℝ (Set.range a) = ⊤) :
    Bornology.IsBounded (constraintPolytope a) := by
  rcases (constraintLinearMap a).injective_iff_antilipschitz.mp
      (constraintLinearMap_injective_of_span a hspan) with
    ⟨K, _hKpos, hanti⟩
  refine isBounded_iff_forall_norm_le.2 ⟨(K : ℝ), ?_⟩
  intro x hx
  have hMx : ‖constraintLinearMap a x‖ ≤ (1 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    simpa [constraintLinearMap, Real.norm_eq_abs] using hx j
  calc
    ‖x‖ ≤ (K : ℝ) * ‖constraintLinearMap a x‖ := by
      simpa using hanti.le_mul_norm (map_zero (constraintLinearMap a)) x
    _ ≤ (K : ℝ) * 1 := by
      exact mul_le_mul_of_nonneg_left hMx K.coe_nonneg
    _ = (K : ℝ) := by
      rw [mul_one]
end OlevskiiGram
