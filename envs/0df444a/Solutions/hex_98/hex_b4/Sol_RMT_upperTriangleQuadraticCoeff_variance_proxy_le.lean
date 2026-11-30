-- Prove2me | solution 1 for RMT.upperTriangleQuadraticCoeff_variance_proxy_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:59.759356+00:00
-- url     : https://prove2.me/submissions/598b2bb2-c299-4ce7-a1bd-9b41ac6223b9

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_1a.hex_cd.Thm_RMT_sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) (K : ℝ) :
    (((∑ p : UpperTriangleIndex n,
      Real.toNNReal (upperTriangleQuadraticCoeff x p ^ 2) *
        Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) ≤ (2 * K) ^ 2 := by
  rw [NNReal.coe_sum]
  simp only [NNReal.coe_mul]
  calc
    (∑ p : UpperTriangleIndex n,
        ↑(Real.toNNReal (upperTriangleQuadraticCoeff x p ^ 2)) *
          ↑(Real.toNNReal (K ^ 2)))
        = ∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2 * K ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Real.coe_toNNReal _ (sq_nonneg (upperTriangleQuadraticCoeff x p)),
            Real.coe_toNNReal _ (sq_nonneg K)]
    _ = (∑ p : UpperTriangleIndex n, upperTriangleQuadraticCoeff x p ^ 2) * K ^ 2 := by
          rw [Finset.sum_mul]
    _ ≤ 4 * K ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (sum_upperTriangleQuadraticCoeff_sq_le_four_of_norm_le_one hx) (sq_nonneg K)
    _ = (2 * K) ^ 2 := by ring
end RMT
