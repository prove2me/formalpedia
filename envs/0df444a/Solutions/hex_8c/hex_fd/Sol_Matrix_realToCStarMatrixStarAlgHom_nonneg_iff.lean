-- Prove2me | solution 1 for Matrix.realToCStarMatrixStarAlgHom_nonneg_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:33.722389+00:00
-- url     : https://prove2.me/submissions/5760312b-c83c-40ed-a820-70e26ba17fce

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
import Theorems.hex_5d.hex_19.Thm_Matrix_realMatrix_posSemidef_of_complexification_posSemidef
import Theorems.hex_08.hex_e1.Thm_Matrix_cstarMatrix_nonneg_iff_matrix_posSemidef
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
theorem _root_.solution {A : Matrix n n ℝ} :
    0 ≤ realMatrixToCStarMatrixStarAlgHom (n := n) A ↔ 0 ≤ A := by
  constructor
  · intro hA
    rw [Matrix.nonneg_iff_posSemidef]
    apply realMatrix_posSemidef_of_complexification_posSemidef (n := n)
    rw [← cstarMatrix_nonneg_iff_matrix_posSemidef]
    rw [CStarMatrix.ofMatrix_eq_ofMatrixStarAlgEquiv]
    simpa [realMatrixToCStarMatrixStarAlgHom] using hA
  · intro hA
    exact map_nonneg (realMatrixToCStarMatrixStarAlgHom (n := n)) hA
end Matrix
