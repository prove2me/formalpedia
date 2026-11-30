-- Prove2me | solution 1 for Matrix.real_relativeEntropy_integral_representation_density
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:43.01136+00:00
-- url     : https://prove2.me/submissions/1d9eb4b8-4bba-427e-b828-d58885f55f6a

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
import Theorems.hex_99.hex_38.Thm_Matrix_real_relativeEntropy_integral_representation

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
        (t / (1 + t) ^ 2) * ((a - b) ^ 2 / (a + t * b)) =
      a * (Real.log a - Real.log b) - (a - b) := by
  calc
    ∫ t in Set.Ioi (0 : ℝ),
        (t / (1 + t) ^ 2) * ((a - b) ^ 2 / (a + t * b))
        = ∫ t in Set.Ioi (0 : ℝ),
            ((a - b) ^ 2 * t) / ((a + t * b) * (1 + t) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro t ht
      have hden₁ : a + t * b ≠ 0 := by
        exact (add_pos_of_pos_of_nonneg ha (mul_nonneg (le_of_lt ht) hb.le)).ne'
      have hden₂ : (1 + t) ^ 2 ≠ 0 := by
        have ht0 : 0 < t := ht
        have h1t : 1 + t ≠ 0 := by linarith
        exact pow_ne_zero 2 h1t
      field_simp [hden₁, hden₂]
    _ = a * (Real.log a - Real.log b) - (a - b) :=
      real_relativeEntropy_integral_representation ha hb
end Matrix
