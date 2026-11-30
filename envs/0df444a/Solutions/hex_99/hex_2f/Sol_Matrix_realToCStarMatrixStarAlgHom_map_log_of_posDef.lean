-- Prove2me | solution 1 for Matrix.realToCStarMatrixStarAlgHom_map_log_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:21:57.058169+00:00
-- url     : https://prove2.me/submissions/6ae3df09-a568-4d05-88de-f9cec1ffb4c4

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
theorem _root_.solution {X : Matrix n n ℝ} (hX : X.PosDef) :
    realMatrixToCStarMatrixStarAlgHom (n := n) (CFC.log X) =
      CFC.log (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by
  letI : IsometricContinuousFunctionalCalculus ℝ (CStarMatrix n n ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A := CStarMatrix n n ℂ)
  let φ := realMatrixToCStarMatrixStarAlgHom (n := n)
  have hXsa : IsSelfAdjoint X := hX.isHermitian
  have hφcont : Continuous φ := φ.toAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hφXsa : IsSelfAdjoint (φ X) := hXsa.map φ
  have hspos : ∀ x ∈ spectrum ℝ X, 0 < x := by
    exact (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos (R := ℝ) X).mp
      hX.isStrictlyPositive
  have hcont : ContinuousOn Real.log (spectrum ℝ X) := by
    exact Real.continuousOn_log.mono fun x hx => ne_of_gt (hspos x hx)
  change φ (cfc (p := IsSelfAdjoint) Real.log X) =
    cfc (p := IsSelfAdjoint) Real.log (φ X)
  exact StarAlgHom.map_cfc (p := IsSelfAdjoint) (q := IsSelfAdjoint)
    φ Real.log X (hf := hcont) (hφ := hφcont) (ha := hXsa) (hφa := hφXsa)
end Matrix
