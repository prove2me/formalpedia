-- Prove2me | solution 1 for RMT.matrixOperatorNorm_tail_le_of_upperTriangle_max_psi2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:39.147128+00:00
-- url     : https://prove2.me/submissions/12dc55b3-c8ad-40ff-9b56-ffff458d7b72

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_28.hex_57.Thm_RMT_entry_hasSubgaussianMGF_two_mul_max
import Theorems.hex_fd.hex_e6.Thm_RMT_matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian
import Theorems.hex_43.hex_16.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_finite_psi2
import Theorems.hex_c3.hex_aa.Thm_RMT_HasIndependentMeanZeroSubGaussianUpperTriangle_randomMatrix_isSymm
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
theorem _root_.solution {n : ℕ} (hn : 0 < n)
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ)
    (h_repr : ∀ ω x,
      inner ℝ ((randomMatrix A ω).toEuclideanLin x) x =
        ∑ p : UpperTriangleIndex n,
          upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
    {K u : ℝ}
    (hK_def : K = maxMatrixEntrySubGaussianPsi2Norm A μ) (hK : 0 < K) (hu : 0 < u) :
    (μ {ω | 2 * u < matrixOperatorNorm (randomMatrix A ω)}).toReal ≤
      2 * 17 ^ n * exp (-u ^ 2 / (32 * K ^ 2)) := by
  have hK2 : 0 < 2 * K := by nlinarith
  have htail :=
    matrixOperatorNorm_tail_le_of_upperTriangle_subgaussian
      (A := A) (μ := μ) (K := 2 * K) (u := u) hn
      (fun ω => hA.randomMatrix_isSymm ω) h_repr hK2 hA.independent_upper
      (fun p =>
        entry_hasSubgaussianMGF_two_mul_max
          (A := A) (μ := μ) hK_def hK hA.finite_psi2 p.val.1 p.val.2)
      hu
  have hden : 8 * (2 * K) ^ 2 = 32 * K ^ 2 := by ring
  simpa [hden] using htail
end RMT
