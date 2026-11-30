-- Prove2me | solution 1 for OlevskiiGram.positiveSemidefinite_trace_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:44:32.117771+00:00
-- url     : https://prove2.me/submissions/4dabea0c-2fd8-4157-be11-679da453651f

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
import Theorems.hex_dc.hex_35.Thm_OlevskiiGram_realPSD_posSemidef

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {n : Type*} [Fintype n]
    (B C : Matrix n n ℝ) :
    RealSymmetric B → RealSymmetric C → RealPSD B → RealPSD C →
      0 ≤ (B * C).trace := by
  classical
  intro hBsym hCsym hBpsd hCpsd
  have hBpos : B.PosSemidef := realPSD_posSemidef B hBsym hBpsd
  have hCpos : C.PosSemidef := realPSD_posSemidef C hCsym hCpsd
  obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hCpos.nonneg
  rw [hS]
  calc
    0 ≤ (S * B * star S).trace := (hBpos.mul_mul_conjTranspose_same S).trace_nonneg
    _ = (B * (star S * S)).trace := by
      rw [← Matrix.trace_mul_cycle B (star S) S]
      rw [Matrix.mul_assoc]
end OlevskiiGram
