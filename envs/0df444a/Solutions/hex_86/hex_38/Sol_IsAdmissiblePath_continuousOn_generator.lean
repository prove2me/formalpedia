-- Prove2me | solution 1 for IsAdmissiblePath.continuousOn_generator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:57.973425+00:00
-- url     : https://prove2.me/submissions/3809edbe-03b9-4bcd-ad06-28607dde45dc

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d3.hex_50.Thm_ofReal_norm_le_traceNorm

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
open IsAdmissiblePath
variable {b : ℝ} {U : ℝ → E →L[ℂ] E}
namespace IsAdmissiblePath
theorem _root_.solution (hU : IsAdmissiblePath b U) :
    ContinuousOn (generator U b) (Icc 0 b) := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := hU.traceNorm_continuous t ht
  have h2 : Tendsto (fun s => ENNReal.ofReal ‖generator U b s - generator U b t‖)
      (𝓝[Icc 0 b] t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      (fun s => ofReal_norm_le_traceNorm _)
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  simpa [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _)] using h3
end IsAdmissiblePath
