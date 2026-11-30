-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.row_projection_second_moment_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:28:15.196158+00:00
-- url     : https://prove2.me/submissions/9986b75b-f27d-4a85-904c-ed65d1453086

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
namespace RMT
namespace HasIndependentMeanZeroIsotropicSubGaussianRows
theorem _root_.solution
    {m n : ℕ} {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    ∫ ω, (inner ℝ (randomMatrixRowVector A i ω) x) ^ 2 ∂μ = 1 := by
  simpa [hx] using hA.isotropic i x
end HasIndependentMeanZeroIsotropicSubGaussianRows
end RMT
