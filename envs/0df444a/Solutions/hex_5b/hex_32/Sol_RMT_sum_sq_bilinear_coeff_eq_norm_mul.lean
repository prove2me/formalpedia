-- Prove2me | solution 1 for RMT.sum_sq_bilinear_coeff_eq_norm_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:44.306324+00:00
-- url     : https://prove2.me/submissions/96f432d4-8859-43f1-b2fe-1d67d16027e9

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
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
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ p : Fin m × Fin n, (x p.2 * y p.1) ^ 2) = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hprod :
      (∑ p : Fin m × Fin n, (x.ofLp p.2 * y.ofLp p.1) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin n, (x.ofLp j * y.ofLp i) ^ 2 := by
    simpa using
      (Finset.sum_product' (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin n))
        (fun i j => (x.ofLp j * y.ofLp i) ^ 2))
  rw [hprod]
  calc
    (∑ i : Fin m, ∑ j : Fin n, (x.ofLp j * y.ofLp i) ^ 2)
        = ∑ i : Fin m, (y.ofLp i) ^ 2 * ∑ j : Fin n, (x.ofLp j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = (∑ i : Fin m, (y.ofLp i) ^ 2) * ∑ j : Fin n, (x.ofLp j) ^ 2 := by
          rw [Finset.sum_mul]
    _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
end RMT
