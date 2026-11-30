-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_conjStarAlgAut_diagonal_mulVec_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:42.190523+00:00
-- url     : https://prove2.me/submissions/41d30573-4857-4301-aea4-e3ab899fa88e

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
import Theorems.hex_30.hex_18.Thm_Matrix_leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (U : unitaryGroup n ℝ) (d e : n → ℝ) (X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U (diagonal d))
        (Unitary.conjStarAlgAut ℝ _ U (diagonal e)) t *ᵥ
      vec (Unitary.conjStarAlgAut ℝ _ U X) =
        vec (Unitary.conjStarAlgAut ℝ _ U
          (diagonal d * X + t • (X * diagonal e))) := by
  exact leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec U (diagonal d) (diagonal e) X t
end Matrix
