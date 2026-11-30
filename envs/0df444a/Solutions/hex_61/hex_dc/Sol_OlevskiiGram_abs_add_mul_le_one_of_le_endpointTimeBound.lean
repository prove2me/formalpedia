-- Prove2me | solution 1 for OlevskiiGram.abs_add_mul_le_one_of_le_endpointTimeBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:57:20.651906+00:00
-- url     : https://prove2.me/submissions/819f51a2-47cb-4f2f-a7ff-2e3d11f7a225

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

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution {u v t : ℝ}
    (hu : |u| ≤ 1) (htnonneg : 0 ≤ t)
    (htle : t ≤ endpointTimeBound u v) :
    |u + t * v| ≤ 1 := by
  have hu_bounds := abs_le.mp hu
  by_cases hvpos : 0 < v
  · have hvnonneg : 0 ≤ v := le_of_lt hvpos
    have ht_v_le : t * v ≤ 1 - u := by
      have hmul := mul_le_mul_of_nonneg_right htle hvnonneg
      have hvne : v ≠ 0 := ne_of_gt hvpos
      simpa [endpointTimeBound, hvpos, div_mul_cancel₀ (1 - u) hvne] using hmul
    have hlower : -1 ≤ u + t * v := by
      have htv_nonneg : 0 ≤ t * v := mul_nonneg htnonneg hvnonneg
      linarith
    have hupper : u + t * v ≤ 1 := by
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  · by_cases hvzero : v = 0
    · simpa [hvzero] using hu
    · have hvneg : v < 0 := lt_of_le_of_ne (le_of_not_gt hvpos) hvzero
      have hvnonpos : v ≤ 0 := le_of_lt hvneg
      have hbound_v_le : -1 - u ≤ t * v := by
        have hmul := mul_le_mul_of_nonpos_right htle hvnonpos
        rw [endpointTimeBound, if_neg hvpos] at hmul
        rw [div_mul_cancel₀ (-1 - u) hvzero] at hmul
        exact hmul
      have hlower : -1 ≤ u + t * v := by
        linarith
      have htv_nonpos : t * v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htnonneg hvnonpos
      have hupper : u + t * v ≤ 1 := by
        linarith
      exact abs_le.mpr ⟨hlower, hupper⟩
end OlevskiiGram
