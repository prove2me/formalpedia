-- Prove2me | solution 1 for RMT.entry_hasSubgaussianMGF_of_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:28:21.543515+00:00
-- url     : https://prove2.me/submissions/68e4fcde-d6c8-4fe0-92da-eb6819c7ff98

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_59.hex_7d.Thm_RMT_subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm
import Theorems.hex_60.hex_c1.Thm_hasSubgaussianMGF_of_subGaussianPsi2Norm_le


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    {A : Fin m → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ)
    (hfinite : ∀ i j, HasFiniteSubGaussianPsi2Norm (A i j) μ)
    (i : Fin m) (j : Fin n) :
    HasSubgaussianMGF (A i j) ⟨K ^ 2, sq_nonneg K⟩ μ := by
  have hnorm_le :
      subGaussianPsi2Norm (A i j) μ ≤ K := by
    rw [hK_def]
    exact subGaussianPsi2Norm_le_maxMatrixEntrySubGaussianPsi2Norm A μ i j
  exact hasSubgaussianMGF_of_subGaussianPsi2Norm_le (hfinite i j) hnorm_le
end RMT
