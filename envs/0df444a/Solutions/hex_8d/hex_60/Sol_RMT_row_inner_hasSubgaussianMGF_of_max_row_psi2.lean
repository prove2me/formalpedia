-- Prove2me | solution 1 for RMT.row_inner_hasSubgaussianMGF_of_max_row_psi2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:25.877255+00:00
-- url     : https://prove2.me/submissions/a80ebc64-1b00-4e33-821f-4a57064037ad

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_3a.hex_8b.Thm_RMT_hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_le
import Theorems.hex_c3.hex_fc.Thm_RMT_subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hK_def : K = maxMatrixRowSubGaussianPsi2Norm A μ)
    (hfinite : ∀ i, HasFiniteSubGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ)
    (i : Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) :
    HasSubgaussianMGF (fun ω => inner ℝ (randomMatrixRowVector A i ω) x)
      ⟨K ^ 2, sq_nonneg K⟩ μ := by
  have hnorm_le :
      subGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ ≤ K := by
    rw [hK_def]
    exact subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm A μ i
  exact hasSubgaussianMGF_inner_of_subGaussianVectorPsi2Norm_le (hfinite i) hnorm_le hx
end RMT
