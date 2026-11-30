-- Prove2me | solution 1 for OlevskiiGram.trace_mul_realConvexCombination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:21:18.222408+00:00
-- url     : https://prove2.me/submissions/043f8a94-b2b4-484f-9c91-11b2bb1e0c12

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
theorem _root_.solution
    {n : Type*} [Fintype n]
    {m : ℕ} (A G : Matrix n n ℝ) (p : Fin m → ℝ) (q : Fin m → n → ℝ)
    (hentry : ∀ a b, G a b = ∑ r, p r * q r a * q r b) :
    (A * G).trace = ∑ r, p r * realQuadraticForm A (q r) := by
  calc
    (A * G).trace = ∑ i, ∑ j, A i j * G j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ i, ∑ j, A i j * (∑ r, p r * q r j * q r i) := by
      simp [hentry]
    _ = ∑ i, ∑ j, ∑ r, A i j * (p r * q r j * q r i) := by
      simp [Finset.mul_sum]
    _ = ∑ r, ∑ i, ∑ j, A i j * (p r * q r j * q r i) := by
      rw [show (∑ i, ∑ j, ∑ r, A i j * (p r * q r j * q r i)) =
          ∑ i, ∑ r, ∑ j, A i j * (p r * q r j * q r i) by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [Finset.sum_comm]]
      rw [Finset.sum_comm]
    _ = ∑ r, p r * realQuadraticForm A (q r) := by
      simp [realQuadraticForm, Finset.mul_sum, mul_comm, mul_left_comm]
end OlevskiiGram
