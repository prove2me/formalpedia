-- Prove2me | solution 1 for RMT.abs_inner_toEuclideanLin_le_matrixOperatorNorm_mul_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:30.975211+00:00
-- url     : https://prove2.me/submissions/14b0e2d7-6922-424c-a8ef-7d211e0eb116

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |inner ℝ (A.toEuclideanLin x) x| ≤ matrixOperatorNorm A * ‖x‖ ^ 2 := by
  have hAx :
      ‖A.toEuclideanLin x‖ ≤ matrixOperatorNorm A * ‖x‖ := by
    simpa [matrixOperatorNorm] using A.toEuclideanLin.toContinuousLinearMap.le_opNorm x
  calc
    |inner ℝ (A.toEuclideanLin x) x| ≤ ‖A.toEuclideanLin x‖ * ‖x‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (matrixOperatorNorm A * ‖x‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right hAx (norm_nonneg x)
    _ = matrixOperatorNorm A * ‖x‖ ^ 2 := by ring
end RMT
