-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroIsotropicSubGaussianRows.max_row_psi2_sq_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:59:02.92696+00:00
-- url     : https://prove2.me/submissions/f4eed6cc-9045-4145-a3de-b3259082d870

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_8d.hex_60.Thm_RMT_row_inner_hasSubgaussianMGF_of_max_row_psi2
import Theorems.hex_50.hex_b7.Thm_RMT_HasIndependentMeanZeroIsotropicSubGaussianRows_row_projection_second_moment_one
import Theorems.hex_f6.hex_d5.Thm_RMT_one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param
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
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroIsotropicSubGaussianRows A μ)
    {K : ℝ} (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ) (hK : 0 < K) :
    1 / (4 * exp 1 ^ 2) ≤ K ^ 2 := by
  let i0 : Fin m := ⟨0, hm⟩
  let j0 : Fin n := ⟨0, hn⟩
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j0 (1 : ℝ)
  have hx : ‖x‖ = 1 := by
    simp [x]
  have hbase :
      HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i0 ω) x)
        ⟨K ^ 2, sq_nonneg K⟩ μ :=
    row_inner_hasSubgaussianMGF_of_max_row_psi2
      (A := A) (μ := μ) hK_def hA.finite_row_psi2 i0 hx
  have hsubG :
      HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i0 ω) x)
        ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by
    refine hasSubgaussianMGF_mono_param hbase ?_
    change K ^ 2 ≤ (2 * K) ^ 2
    nlinarith [sq_nonneg K]
  exact one_div_four_exp_sq_le_sq_of_subgaussian_second_moment_one hK hsubG
    (hA.row_projection_second_moment_one i0 hx)
end HasIndependentMeanZeroIsotropicSubGaussianRows
end RMT
