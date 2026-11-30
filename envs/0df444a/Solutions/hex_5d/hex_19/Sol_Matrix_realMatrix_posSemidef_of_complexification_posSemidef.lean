-- Prove2me | solution 1 for Matrix.realMatrix_posSemidef_of_complexification_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:10.782853+00:00
-- url     : https://prove2.me/submissions/6d2afd97-3741-4659-b888-74850ca3a72d

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution {A : Matrix n n ℝ}
    (hA : (realMatrixToComplexMatrixStarAlgHom (n := n) A).PosSemidef) :
    A.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec] at hA ⊢
  constructor
  · refine IsHermitian.ext fun i j => ?_
    have hij := hA.1.apply i j
    exact Complex.ofReal_injective (by simpa [realMatrixToComplexMatrixStarAlgHom] using hij)
  · intro x
    let z : n → ℂ := fun i => (x i : ℂ)
    have hz := hA.2 z
    have hquad :
        star z ⬝ᵥ ((realMatrixToComplexMatrixStarAlgHom (n := n) A) *ᵥ z) =
          ((star x ⬝ᵥ (A *ᵥ x) : ℝ) : ℂ) := by
      simp [z, realMatrixToComplexMatrixStarAlgHom, dotProduct, Matrix.mulVec,
        Finset.mul_sum]
    rw [hquad] at hz
    exact Complex.zero_le_real.mp hz
end Matrix
