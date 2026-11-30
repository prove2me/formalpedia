-- Prove2me | solution 1 for Matrix.real_relativeEntropy_integral_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:11.535787+00:00
-- url     : https://prove2.me/submissions/a931011f-85ed-4f4c-9475-80d1d5981f73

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
import Theorems.hex_c9.hex_6e.Thm_Matrix_real_log_perspective_integral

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
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in Set.Ioi (0 : ℝ),
        ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2) =
      a * (Real.log a - Real.log b) - (a - b) := by
  have hx : 0 < a / b := div_pos ha hb
  have hpoint :
      Set.EqOn
        (fun t : ℝ => ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2))
        (fun t : ℝ => b * ((((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hbne : b ≠ 0 := hb.ne'
    have hden₁ : a + t * b ≠ 0 := by positivity
    have hden₂ : a / b + t ≠ 0 := by
      have : 0 < a / b + t := by positivity
      exact this.ne'
    have hden₃ : 1 + t ≠ 0 := by positivity
    field_simp [hbne, hden₁, hden₂, hden₃]
  calc
    ∫ t in Set.Ioi (0 : ℝ), ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2)
        = ∫ t in Set.Ioi (0 : ℝ),
            b * ((((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)) := by
      exact setIntegral_congr_fun measurableSet_Ioi hpoint
    _ = b * (∫ t in Set.Ioi (0 : ℝ),
            (((a / b) - 1) ^ 2 * t) / (((a / b) + t) * (1 + t) ^ 2)) := by
      rw [integral_const_mul]
    _ = b * ((a / b) * Real.log (a / b) - (a / b) + 1) := by
      rw [real_log_perspective_integral hx]
    _ = a * (Real.log a - Real.log b) - (a - b) := by
      rw [Real.log_div ha.ne' hb.ne']
      field_simp [hb.ne']
      ring
end Matrix
