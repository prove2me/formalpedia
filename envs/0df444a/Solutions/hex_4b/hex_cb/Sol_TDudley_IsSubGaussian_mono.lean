-- Prove2me | solution 1 for TDudley.IsSubGaussian_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:08.899848+00:00
-- url     : https://prove2.me/submissions/551886e4-60eb-43e4-8935-d7b1a8d817b3

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_91.hex_dc.Thm_IsSubGaussian_integrable_exp_mul


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution {α : Type*} [MeasurableSpace α]
  {X : α → ℝ} {σ_sq σ_sq' : ℝ} {μ : MeasureTheory.Measure α}
  (h : IsSubGaussian X σ_sq μ) (hle : σ_sq ≤ σ_sq') :
  IsSubGaussian X σ_sq' μ := by
    obtain ⟨ h₁, h₂ ⟩ := h;
    refine' ⟨ _, _ ⟩;
    linarith;
    constructor;
    · intro t;
      convert h₂.integrable_exp_mul t using 1;
    · intro t;
      exact le_trans ( h₂.mgf_le t ) ( Real.exp_le_exp.mpr ( by
        gcongr
        exact hle ) )
end TDudley
