-- Prove2me | solution 1 for RMT.HasSubgaussianMGF.measure_abs_ge_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:32:06.500404+00:00
-- url     : https://prove2.me/submissions/70577f43-7381-47f0-af13-700d6c90ab41

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul
import Theorems.hex_01.hex_cc.Thm_chernoff_bound_subGaussian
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
namespace HasSubgaussianMGF
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {σ u : ℝ} (hσ : 0 < σ)
    (hX : HasSubgaussianMGF X ⟨σ ^ 2, sq_nonneg σ⟩ μ) (hu : 0 < u) :
    (μ {ω | u ≤ |X ω|}).toReal ≤ 2 * exp (-u ^ 2 / (2 * σ ^ 2)) := by
  have hpos :
      (μ {ω | u ≤ X ω}).toReal ≤ exp (-u ^ 2 / (2 * σ ^ 2)) :=
    chernoff_bound_subGaussian hσ hu
      (fun t => by
        calc
          cgf X μ t ≤ ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 :=
            hX.cgf_le t
          _ = t ^ 2 * σ ^ 2 / 2 := by
            simp [mul_comm])
      (fun t => hX.integrable_exp_mul t)
  have hneg :
      (μ {ω | u ≤ -X ω}).toReal ≤ exp (-u ^ 2 / (2 * σ ^ 2)) :=
    chernoff_bound_subGaussian hσ hu
      (fun t => by
        change cgf (-X) μ t ≤ t ^ 2 * σ ^ 2 / 2
        calc
          cgf (-X) μ t ≤ ((⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) : ℝ) * t ^ 2 / 2 :=
            hX.neg.cgf_le t
          _ = t ^ 2 * σ ^ 2 / 2 := by
            simp [mul_comm])
      (fun t => hX.neg.integrable_exp_mul t)
  have h_subset :
      {ω | u ≤ |X ω|} ⊆ {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
    rcases le_or_gt 0 (X ω) with hXω | hXω
    · left
      simpa [abs_of_nonneg hXω] using hω
    · right
      simpa [abs_of_neg hXω] using hω
  calc
    (μ {ω | u ≤ |X ω|}).toReal
        ≤ (μ ({ω | u ≤ X ω} ∪ {ω | u ≤ -X ω})).toReal := by
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h_subset)
    _ ≤ (μ {ω | u ≤ X ω}).toReal + (μ {ω | u ≤ -X ω}).toReal := by
          rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
            (measure_union_le _ _)
    _ ≤ exp (-u ^ 2 / (2 * σ ^ 2)) + exp (-u ^ 2 / (2 * σ ^ 2)) :=
          add_le_add hpos hneg
    _ = 2 * exp (-u ^ 2 / (2 * σ ^ 2)) := by ring
end HasSubgaussianMGF
end RMT
