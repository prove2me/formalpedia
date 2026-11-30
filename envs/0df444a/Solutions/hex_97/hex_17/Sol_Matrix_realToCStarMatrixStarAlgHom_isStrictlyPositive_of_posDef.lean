-- Prove2me | solution 1 for Matrix.realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:22:00.342129+00:00
-- url     : https://prove2.me/submissions/c8eba3e1-04d2-4f0e-90be-451ab6f94edc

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
theorem _root_.solution
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    IsStrictlyPositive (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
  have hnonneg :
      0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) X := by
    exact map_nonneg (realMatrixToCStarMatrixStarAlgHom (n := n)) hX.posSemidef.nonneg
  have hunit : IsUnit (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
    exact hX.isUnit.map (realMatrixToCStarMatrixStarAlgHom (n := n)).toRingHom
  exact hunit.isStrictlyPositive hnonneg
end Matrix
