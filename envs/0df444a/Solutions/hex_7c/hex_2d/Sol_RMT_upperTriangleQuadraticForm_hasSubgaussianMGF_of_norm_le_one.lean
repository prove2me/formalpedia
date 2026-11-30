-- Prove2me | solution 1 for RMT.upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:00:36.277379+00:00
-- url     : https://prove2.me/submissions/0fb1249c-0139-4567-9a37-69dfaf80615d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_98.hex_b4.Thm_RMT_upperTriangleQuadraticCoeff_variance_proxy_le
import Theorems.hex_22.hex_0f.Thm_RMT_upperTriangleQuadraticForm_hasSubgaussianMGF_explicit
import Theorems.hex_24.hex_82.Thm_HansonWright_hasSubgaussianMGF_mono_param
import Theorems.hex_ab.hex_de.Thm_hasSubgaussianMGF_mono_param


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} {K : ℝ}
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    HasSubgaussianMGF
      (fun ω => ∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω)
      ⟨(2 * K) ^ 2, sq_nonneg (2 * K)⟩ μ := by
  have h :=
    upperTriangleQuadraticForm_hasSubgaussianMGF_explicit
      (A := A) (μ := μ) (K := K) h_indep hA_subG x
  refine HansonWright.hasSubgaussianMGF_mono_param h ?_
  change (((∑ p : UpperTriangleIndex n,
      Real.toNNReal (upperTriangleQuadraticCoeff x p ^ 2) *
        Real.toNNReal (K ^ 2)) : ℝ≥0) : ℝ) ≤ (2 * K) ^ 2
  exact upperTriangleQuadraticCoeff_variance_proxy_le hx K
end RMT
