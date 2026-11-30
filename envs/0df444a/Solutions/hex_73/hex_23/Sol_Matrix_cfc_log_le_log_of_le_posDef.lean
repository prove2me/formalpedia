-- Prove2me | solution 1 for Matrix.cfc_log_le_log_of_le_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:59.981783+00:00
-- url     : https://prove2.me/submissions/efd94cdb-6114-4f89-8b41-9e44e220c293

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
import Theorems.hex_3c.hex_98.Thm_Matrix_realToCStarMatrixStarAlgHom_le_iff
import Theorems.hex_99.hex_2f.Thm_Matrix_realToCStarMatrixStarAlgHom_map_log_of_posDef
import Theorems.hex_97.hex_17.Thm_Matrix_realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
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
theorem _root_.solution {X Y : Matrix n n ℝ}
    (hX : X.PosDef) (hXY : X ≤ Y) :
    CFC.log X ≤ CFC.log Y := by
  letI : IsometricContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := CStarMatrix n n ℂ)
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hY : Y.PosDef := by
    have hdiff : (Y - X).PosSemidef := Matrix.le_iff.mp hXY
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hX.add_posSemidef hdiff
  have hφXY : φ X ≤ φ Y := by
    exact (realToCStarMatrixStarAlgHom_le_iff (n := n)).mpr hXY
  have hφXpos : IsStrictlyPositive (φ X) :=
    realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef hX
  have hlogφ : CFC.log (φ X) ≤ CFC.log (φ Y) := by
    exact CFC.log_le_log hφXY (ha := hφXpos)
  rw [← realToCStarMatrixStarAlgHom_le_iff (n := n)]
  simpa [φ, realToCStarMatrixStarAlgHom_map_log_of_posDef hX,
    realToCStarMatrixStarAlgHom_map_log_of_posDef hY] using hlogφ
end Matrix
