-- Prove2me | solution 1 for RMT.bilinear_coeff_variance_proxy_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:33.151291+00:00
-- url     : https://prove2.me/submissions/f8c4baf5-96f8-46f2-8abd-bca5bfb9fb23

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_5b.hex_32.Thm_RMT_sum_sq_bilinear_coeff_eq_norm_mul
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
theorem _root_.solution {m n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) (K : ℝ) :
    (((∑ p : Fin m × Fin n,
      Real.toNNReal ((x p.2 * y p.1) ^ 2) * Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) =
      K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [NNReal.coe_sum]
  simp only [NNReal.coe_mul]
  calc
    (∑ p : Fin m × Fin n,
        ↑(Real.toNNReal ((x p.2 * y p.1) ^ 2)) * ↑(Real.toNNReal (K ^ 2)))
        = ∑ p : Fin m × Fin n, (x p.2 * y p.1) ^ 2 * K ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Real.coe_toNNReal _ (sq_nonneg (x p.2 * y p.1)),
            Real.coe_toNNReal _ (sq_nonneg K)]
    _ = (∑ p : Fin m × Fin n, (x p.2 * y p.1) ^ 2) * K ^ 2 := by
          rw [Finset.sum_mul]
    _ = (‖x‖ ^ 2 * ‖y‖ ^ 2) * K ^ 2 := by
          rw [sum_sq_bilinear_coeff_eq_norm_mul]
    _ = K ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
end RMT
