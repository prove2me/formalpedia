-- Prove2me | solution 1 for RMT.sampleCovarianceDeviationOperatorNorm_event_subset_quarter_centered_quadratic_net
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:36.058837+00:00
-- url     : https://prove2.me/submissions/1d0812b0-0287-4c93-bf17-7739e81870e1

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_0e.hex_30.Thm_RMT_sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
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
theorem _root_.solution
    {m n : ℕ} {A : Fin m → Fin n → Ω → ℝ} {u : ℝ}
    (N : CenteredMatrixBilinearNet n n (1 / 4)) (hu : 0 ≤ u) :
    {ω | 2 * u < sampleCovarianceDeviationOperatorNorm (randomMatrix A ω)} ⊆
      ⋃ x ∈ N.domainNet,
        {ω |
          u < |(m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2|} := by
  intro ω hω
  by_contra hω_union
  have hnet : ∀ x ∈ N.domainNet,
      |(m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2| ≤ u := by
    intro x hx
    have hnot_x :
        ω ∉ {ω |
          u < |(m : ℝ)⁻¹ * ‖(randomMatrix A ω).toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2|} := by
      intro hmem
      exact hω_union (Set.mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
    exact le_of_not_gt (by simpa using hnot_x)
  have hnorm :
      sampleCovarianceDeviationOperatorNorm (randomMatrix A ω) ≤ 2 * u :=
    sampleCovarianceDeviationOperatorNorm_le_two_mul_of_quarter_centered_quadratic_net
      (randomMatrix A ω) N hu hnet
  exact (not_le_of_gt hω) hnorm
end RMT
