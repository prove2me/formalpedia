-- Prove2me | solution 1 for RMT.upperTriangleQuadraticForm_tail_of_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:13.113548+00:00
-- url     : https://prove2.me/submissions/47eb87e3-f8c1-46d5-ab3a-553ac1077b14

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_7c.hex_2d.Thm_RMT_upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one
import Theorems.hex_bd.hex_51.Thm_RMT_HasSubgaussianMGF_measure_abs_ge_le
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
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ] {K u : ℝ}
    (hK : 0 < K)
    (h_indep : iIndepFun (fun p : UpperTriangleIndex n => A p.val.1 p.val.2) μ)
    (hA_subG : ∀ p : UpperTriangleIndex n,
      HasSubgaussianMGF (A p.val.1 p.val.2) ⟨K ^ 2, sq_nonneg K⟩ μ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) (hu : 0 < u) :
    (μ {ω |
      u ≤ |∑ p : UpperTriangleIndex n,
        upperTriangleQuadraticCoeff x p * A p.val.1 p.val.2 ω|}).toReal ≤
      2 * exp (-u ^ 2 / (8 * K ^ 2)) := by
  have hK2 : 0 < 2 * K := by nlinarith
  have htail :=
    HasSubgaussianMGF.measure_abs_ge_le hK2
      (upperTriangleQuadraticForm_hasSubgaussianMGF_of_norm_le_one
        (A := A) (μ := μ) (K := K) h_indep hA_subG hx) hu
  have hden : 2 * (2 * K) ^ 2 = 8 * K ^ 2 := by ring
  simpa [hden] using htail
end RMT
